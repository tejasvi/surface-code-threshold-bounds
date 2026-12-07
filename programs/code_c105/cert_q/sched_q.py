"""q = .102 certificate scheduler for one box (copy of REDACTED_NAME box/sched2.py REDACTED_SHA with the code at the top level of the run dir, a partial-line repair before every launch and logs under res_q103/; B1 / B1b box rules).  Every job runs in its OWN transient systemd scope with a
per-process memory cap:  sudo -n systemd-run --scope --uid --gid --unit=<prefix>-j<idx>-t<launch epoch> -p MemoryMax=<MEM>G
-p MemorySwapMax=0 -p CollectMode=inactive-or-failed -- ...  (q = .103 kit: a fresh unit name per launch, and failed
scopes are collected, so an OOM-killed scope never blocks the rerun of its job)
Job file lines:  MEM_GB NSAMP OUT SCRIPT ARG...   (SCRIPT relative to the run dir; OUT and NSAMP repeat the driver's
arguments for the done test: a job whose OUT already has >= NSAMP lines is skipped; drivers resume by line count).
At most NW jobs run, and the sum of MEM_GB stays <= CAP_GB; first fit in file order.  Before starting, and again before
every launch round, the free space of the output filesystem must be >= DISK_FLOOR_GB (df bytes, never rounded GiB);
below it the scheduler launches nothing new and waits.  Run it inside its qrun unit under coreh_guard_v2 --run.
Watchdog: a job running longer than JOB_MAXSEC (default 36000 s; a chunk nominally takes ~2-4 h) is stopped (its own
scope: sudo -n systemctl stop <unit>.scope), counts as failed and is logged in the run records res_q103/watchdog.log.  REG_q102_D6_v1 Sec. 6, "a sample that cannot complete after
3 attempts stops the run": every failed attempt (exit != 0 or watchdog) is logged in res_q103/attempts/<OUT>.txt with the
line counts at its start and end (and "watchdog" for a watchdog stop); a job whose last 3 failed attempts all ended at its current line count (no record
added) is not launched again: res_q103/STALLED_<OUT> is written and the run must stop for a report (ops keeper).
usage: sched_q.py JOBS NW CAP_GB UNIT_PREFIX [DISK_FLOOR_GB=20] [JOB_MAXSEC=36000]   (cwd = the box base dir: code,
res_q103/).  Python: SCHED_PY, else the box venv, else the main venv (TEST runs; SCHED2_NOSCOPE=1 there: no scopes, the
watchdog kills the job's process group)."""
import os, sys, time, shutil, signal, subprocess

PY = os.environ.get("SCHED_PY") or next(p for p in ("REDACTED_PATH/venv-box/bin/python",
                                              "REDACTED_PATH/venv/bin/python") if os.access(p, os.X_OK))


def nlines(p):
    try:
        with open(p) as f:
            return sum(1 for _ in f)
    except FileNotFoundError:
        return 0


def free_bytes(path):
    return shutil.disk_usage(path).free


def fix_partial(p):
    """truncate a chunk file after its last newline (cert_q/fix_partial.py, inline)"""
    if os.path.exists(p) and os.path.getsize(p) > 0:
        b = open(p, "rb").read()
        if not b.endswith(b"\n"):
            k = b.rfind(b"\n")
            open(p, "wb").write(b[:k + 1] if k >= 0 else b"")


def attempts_file(out):
    return os.path.join("res_q103/attempts", os.path.basename(out) + ".txt")


def stalled(out):
    """the last 3 failed attempts all ended at the current line count (REG Sec. 6)"""
    try:
        rows = [l.split() for l in open(attempts_file(out)) if l.strip()]
    except FileNotFoundError:
        return False
    n = nlines(out)
    return len(rows) >= 3 and all(int(r[2]) == n and int(r[1]) == n for r in rows[-3:])


def main():
    jf, nw, cap, prefix = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
    floor = float(sys.argv[5]) if len(sys.argv) > 5 else 20.0
    maxsec = float(sys.argv[6]) if len(sys.argv) > 6 else 36000.0
    noscope = os.environ.get("SCHED2_NOSCOPE") == "1"            # local logic test only (no scopes)
    jobs = []
    for i, line in enumerate(open(jf)):
        t = line.split()
        if t:
            jobs.append((i, float(t[0]), int(t[1]), t[2], t[3], t[4:]))
    os.makedirs("res_q103/logs", exist_ok=True)
    os.makedirs("res_q103/attempts", exist_ok=True)
    uid, gid = os.getuid(), os.getgid()
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               RAYON_NUM_THREADS="1", OPENBLAS_CORETYPE="REDACTED_BLAS_KERNEL", S3P_MARG="ndr16", S3P_NO_MWPM="1",
               PYTHONDONTWRITEBYTECODE="1")
    pending = [j for j in jobs if nlines(j[3]) < j[2]]
    for j in pending[:]:
        if stalled(j[3]):
            pending.remove(j)
            open(f"res_q103/STALLED_{os.path.basename(j[3])}", "a").write(
                f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} 3 failed attempts without progress at {nlines(j[3])} records\n")
            print(f"[sched2] STALLED (REG Sec. 6: 3 attempts without progress): job {j[0]} {j[3]} not launched", flush=True)
    running, nfail = [], 0
    print(f"[sched2] {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} {len(jobs)} jobs, {len(pending)} pending, "
          f"NW={nw}, CAP={cap} GB, disk floor {floor} GiB, job cap {maxsec:.0f} s, free {free_bytes('.') / 2**30:.1f} GiB", flush=True)
    if free_bytes(".") < floor * 2**30:
        print("[sched2] REFUSED: free space below the floor", flush=True)
        sys.exit(3)
    last = 0.0
    while pending or running:
        for r in running[:]:
            p, mem, j, t0, n0, unit, wd = r
            if p.poll() is None and time.time() - t0 > maxsec:
                msg = (f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} job {j[0]} {j[3]} unit {unit} running "
                       f"{time.time() - t0:.0f} s > {maxsec:.0f} s, records {n0} -> {nlines(j[3])}: stopped")
                print(f"[sched2] WATCHDOG: {msg}", flush=True)
                with open("res_q103/watchdog.log", "a") as f:
                    f.write(msg + "\n")
                wd[0] = True
                if noscope:
                    os.killpg(p.pid, signal.SIGKILL)
                else:
                    subprocess.run(["sudo", "-n", "systemctl", "stop", unit + ".scope"], timeout=120)
                try:
                    p.wait(timeout=120)
                except subprocess.TimeoutExpired:
                    pass
            if p.poll() is not None:
                running.remove(r)
                if p.returncode != 0:
                    nfail += 1
                    n1 = nlines(j[3])
                    with open(attempts_file(j[3]), "a") as f:
                        f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} {n0} {n1} rc={p.returncode}"
                                + (" watchdog" if wd[0] else "") + "\n")
                    print(f"[sched2] FAIL rc={p.returncode} job {j[0]} {j[3]} (records {n0} -> {n1})", flush=True)
        used = sum(r[1] for r in running)
        disk_ok = free_bytes(".") >= floor * 2**30
        started = disk_ok
        while started:
            started = False
            for j in pending:
                if len(running) < nw and used + j[1] <= cap:
                    idx, mem, ns, out, script, args = j
                    fix_partial(out)                                  # a preempted run can leave a partial line
                    unit = f"{prefix}-j{idx}-t{int(time.time())}"
                    cmd = ["sudo", "-n", "systemd-run", "--scope", "--quiet", f"--uid={uid}", f"--gid={gid}",
                           f"--unit={unit}", "-p", f"MemoryMax={mem}G", "-p", "MemorySwapMax=0",
                           "-p", "CollectMode=inactive-or-failed", "--",
                           "env"] + [f"{k}={env[k]}" for k in ("HOME", "PATH", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                                                              "MKL_NUM_THREADS", "RAYON_NUM_THREADS", "OPENBLAS_CORETYPE",
                                                              "S3P_MARG", "S3P_NO_MWPM", "PYTHONDONTWRITEBYTECODE")
                                     if k in env] + ["nice", "-n", "10", PY, "-I", "-B", script] + args
                    if noscope:
                        cmd = cmd[cmd.index("env"):]
                    with open(os.path.join("res_q103/logs", os.path.basename(out) + ".log"), "a") as log:
                        p = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, start_new_session=noscope)
                    running.append((p, mem, j, time.time(), nlines(out), unit, [False]))
                    used += mem
                    pending.remove(j)
                    started = True
                    break
        if time.time() - last > 300:
            last = time.time()
            print(f"[sched2] {time.strftime('%H:%M:%S', time.gmtime())}Z running {len(running)} (mem {used:.0f} GB) "
                  f"pending {len(pending)} failed {nfail} free {free_bytes('.') / 2**30:.1f} GiB"
                  + ("" if disk_ok else " DISK FLOOR: not launching"), flush=True)
        time.sleep(2)
    print(f"[sched2] done {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())} failed {nfail}", flush=True)


if __name__ == "__main__":
    main()
