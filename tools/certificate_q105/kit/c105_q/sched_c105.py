"""q = .105 kit scheduler for one box (REDACTED_NAME, REDACTED_NAME/cert105, REDACTED_LABEL S2-lite (c)): the margin study's sched_m103.py
(REDACTED_SHA) with its logs under res_c105/ and a fleet queue in place of a fixed share.
- The job file is appendable. The keeper (ops/assign_c105.py through the keeper) appends jobs in the registered launch
  order, and the scheduler re-reads new lines before every launch round. A job line is never removed or edited.
- res_c105/QUEUE_CLOSED (written by the keeper) says that no more jobs will come. Without it the scheduler waits for new
  lines once its pending jobs are done; with it, it exits when nothing is pending or running.
- res_c105/status.json is written atomically every STATUS_S seconds and at exit: running jobs (index, OUT, MemoryMax),
  pending job indices, jobs done, MemoryMax in use, NW, CAP and the STALL_LIMIT / KIT FAULT states. The keeper reads it
  to assign more jobs and to release an idle box.
- The run rules are sched_m103's, unchanged: one scope per attempt with its MemoryMax, first fit in file order within NW
  and CAP, the disk floor, watchdogs, reruns with MemoryMax x1.5^k, stall lines, STALL_LIMIT and the g8 kit-fault stop.
  There is no look logic on the box: the keeper assigns only eligible jobs (hold-back) and stops the fleet on "fail".
The margin study's header, kept for the run rules:
q = .103 margin study scheduler for one box (REDACTED_NAME's MARGIN_q103_design_v6 Sec. B: run rules as the q = .104 pilot):
the Stage 2 scheduler s2_q/sched_s2.py (code_s2; the pilot's sched_p104.py with res_s104) with its logs under res_c105/
and the study's names; the logic is the pilot's, line for line.  The pilot's: REDACTED_NAME's q = .103 certificate scheduler
c103_q/sched_c103.py REDACTED_SHA with logs under res_p104/ and without the look logic: no hold-back, no stop-on-accept, no
futility stop.  The q = .103 one: REDACTED_NAME's B1d scheduler b1d_q/sched_b1d.py REDACTED_SHA with job lines with the K-thread
driver thr_driver.py too and stall lines flagged bad.  The B1d one: REDACTED_NAME's B1c scheduler b1c_q/sched_b1c.py REDACTED_SHA
with logs under res_b1d/, the watchdog keyed to progress of REDACTED_NAME's v5 B1d design and REDACTED_NAME's g8 kit-fault stop; the
B1c one: the q = .103 kit's cert_q/sched_q.py, a copy of REDACTED_NAME box/sched2.py REDACTED_SHA, with the data step of REDACTED_NAME
B1C_RULE_q103 Part B / REDACTED_NAME B4.35).  Every job runs in its OWN transient systemd scope with a per-process memory cap:
  sudo -n systemd-run --scope --uid --gid --unit=<prefix>-j<idx>-t<launch epoch> -p MemoryMax=<MEM>G -p MemorySwapMax=0
       -p CollectMode=inactive-or-failed -- ...
(a fresh unit name per attempt, and failed scopes are collected, so an OOM-killed attempt never blocks its rerun).
Job file lines:  MEM_GB NSAMP OUT cert_driver.py ARG...  or  MEM_GB NSAMP OUT thr_driver.py TREE K ARG...  (OUT and NSAMP
repeat the driver's arguments for the done test:
a job whose OUT already has >= NSAMP complete lines is done; the driver resumes by line count).  Each line carries its own
point (q, L, R, Rm, mband), so one job list may mix the arms.  At most NW jobs run, and the sum of the MemoryMax of the
running jobs stays <= CAP_GB; first fit in file order.  Before starting, and again before every launch round, the free
space of the output filesystem must be >= DISK_FLOOR_GB (df bytes); below it the scheduler launches nothing new and
waits.  Run it inside its qrun unit under coreh_guard_v2 --run.
Data step (B1d design run_rules: B1c's, with the watchdog keyed to progress and the kit-fault stop):
- a partial last line (a killed or preempted run) is truncated before every launch and before every stall line;
- a failed attempt (exit != 0, an OOM kill, or a watchdog stop through the attempt's own scope, logged in
  res_c105/watchdog.log: the job watchdog, a job running longer than JOB_MAXSEC; or the sample watchdog, a job whose OUT
  has gained no complete line for its no-progress limit, counted from its launch or its last new line: SAMPLE_MAXSEC,
  except for the rerun after a full-limit sample-watchdog stop, which gets RERUN_MAXSEC until its first new line and
  SAMPLE_MAXSEC after it; 0 = off) is logged in res_c105/attempts/<OUT>.txt (tags watchdog, sample_watchdog=<s>,
  rerun_watchdog=<s>) with the
  record counts at its start and end and its MemoryMax, and the job is rerun at once with the same seeds (it resumes by
  line count) and MemoryMax raised to ceil(MEM x 1.5^k), k = the failed attempts in a row that added no record (k <= 2);
- after 3 failed attempts in a row that added no record, sample s (= the record count) cannot complete: a stall line
  {"q", "L", "R", "type", "seed", "s", "stalled": true, "flag": true} (JSON, the chunk's own registered values; a bad
  sample: the stall line counts as flagged and long, design Sec. B) is appended to OUT, logged
  in res_c105/stall_lines.log and the attempts file, and the job continues with sample s + 1;
- slow samples (REDACTED_NAME's v5 B1d design d1, F1: one rerun): a rerun stopped by its rerun limit at the record count
  where it started means sample s cannot complete either: the stall line is written at once, without the 3 attempts
  of the rule above, which still holds for every other failure (a crash, an OOM kill, the job watchdog);
- a kit fault (REDACTED_NAME's gate g8 for the memory reductions, REDACTED_NAME B4.45) is never a sample that cannot complete: a
  failed attempt that no watchdog stopped, whose job log from its launch on holds a Python traceback with a frame in
  r2mem.py, the line "ValueError: assignment destination is read-only" or the line "AssertionError: sign array with a
  value other than +-1", is tagged kit_fault=<signature> in its attempts row (never counted toward the 3 attempts, so
  no stall line can come from it, and the job is not rerun); res_c105/KIT_FAULT_<OUT> is written, nothing new is
  launched, the running jobs end and the scheduler exits 5; it refuses to start (exit 5) while any res_c105/KIT_FAULT_*
  exists, and the keeper stops the run for a report (under engine variant code_r2 none of the three can occur);
- a pattern of stalls stops the box for a report: once this box holds 3 stall lines (res_c105/stall_lines.log) the
  scheduler writes res_c105/STALL_LIMIT and launches nothing new, and the keeper (ops/m103_keeper.sh) stops the run (an
  operational guard against a kit fault, main 31 Oct; it never changes a record).  The stall line itself is always
  written first, so no hard sample is ever withheld (REDACTED_NAME B4.36 c1).  A resume after a STALL STOP (B4.36 c2 (i), on
  REDACTED_NAME's GO) renames STALL_LIMIT to STALL_LIMIT_resolved_<time>; any further stall line on the box stops it again.
usage: sched_c105.py JOBS NW CAP_GB UNIT_PREFIX [DISK_FLOOR_GB=20] [JOB_MAXSEC=36000] [SAMPLE_MAXSEC=0]
[RERUN_MAXSEC=SAMPLE_MAXSEC] [JOBS_ALL]   (cwd = the box base dir: code, res_c105/; c105_q/c105_launch.sh passes the
design's values).  With JOBS_ALL (the registered launch-ordered list the box rebuilt from its own FINAL), every job line
the keeper appends must be a line of JOBS_ALL, byte for byte; an alien line is never launched: res_c105/QUEUE_ALIEN is
written, nothing new launches, the running jobs end and the scheduler exits 8.
Python: SCHED_PY, else the box venv, else the main venv (TEST runs; SCHED2_NOSCOPE=1 there: no scopes, a watchdog kills
the job's process group)."""
import os, re, sys, time, json, math, shutil, signal, subprocess

PY = os.environ.get("SCHED_PY") or next(p for p in ("REDACTED_PATH/venv-box/bin/python",
                                              "REDACTED_PATH/venv/bin/python") if os.access(p, os.X_OK))
STALL_STOP_N = 3                                 # stall lines on a box at which it stops launching (STALL_LIMIT)
STATUS_S = float(os.environ.get("SCHED_STATUS_S", "20"))      # seconds between status.json writes
KITFAULT = (("r2mem frame", re.compile(r'File "(?:[^"]*/)?r2mem\.py", line \d+')),     # REDACTED_NAME g8 (REDACTED_NAME B4.45)
            ("read-only write", re.compile(r"^ValueError: assignment destination is read-only", re.M)),
            ("sign assert", re.compile(r"^AssertionError: sign array with a value other than \+-1", re.M)))


def now():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def ncomplete(p):
    """complete (newline-terminated) lines of a chunk file"""
    try:
        with open(p, "rb") as f:
            return f.read().count(b"\n")
    except FileNotFoundError:
        return 0


def fsize(p):
    try:
        return os.path.getsize(p)
    except FileNotFoundError:
        return -1


def kit_fault(log, off):
    """the g8 kit-fault signature in LOG from byte OFF on (a Python traceback is required), or None"""
    try:
        with open(log, "rb") as f:
            f.seek(off)
            t = f.read().decode(errors="replace")
    except FileNotFoundError:
        return None
    if "Traceback (most recent call last):" not in t:
        return None
    return next((name for name, rx in KITFAULT if rx.search(t)), None)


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
    return os.path.join("res_c105/attempts", os.path.basename(out) + ".txt")


def fails_at(out, n):
    """failed attempts in a row, most recent first, that started and ended at record count n"""
    try:
        rows = [l.split() for l in open(attempts_file(out)) if l.strip()]
    except FileNotFoundError:
        return 0
    k = 0
    for r in reversed(rows):
        if any(x.startswith("kit_fault=") for x in r[3:]):
            continue                                      # g8: a kit fault never counts toward the 3 attempts
        if r[1] == "STALL" or not (int(r[1]) == n and int(r[2]) == n):
            break
        k += 1
    return k


def last_fail(out):
    """the job's last failed-attempt row (STALL and kit-fault rows skipped), split, or None"""
    try:
        rows = [l.split() for l in open(attempts_file(out)) if l.strip()]
    except FileNotFoundError:
        return None
    rows = [r for r in rows if r[1] != "STALL" and not any(x.startswith("kit_fault=") for x in r[3:])]
    return rows[-1] if rows else None


def rerun_at(out, n):
    """the job's last failed attempt was a full-limit sample-watchdog stop that ended at record count n: sample n has had
    its full no-progress limit, so this attempt is its rerun (RERUN_MAXSEC until the first new line)"""
    r = last_fail(out)
    return r is not None and int(r[2]) == n and any(x.startswith("sample_watchdog") for x in r[3:])


def rerun_stalled(out, n):
    """the rerun of sample n was stopped by its rerun limit without a new line: the stall line is due at once (d1 F1)"""
    r = last_fail(out)
    return r is not None and int(r[1]) == n and int(r[2]) == n and any(x.startswith("rerun_watchdog") for x in r[3:])


def n_stall_lines():
    try:
        return sum(1 for l in open("res_c105/stall_lines.log") if l.strip())
    except FileNotFoundError:
        return 0


def stall_line(j):
    """append the stall line of sample s = the record count of job j's chunk file (always); False if the box now holds
    STALL_STOP_N stall lines (res_c105/STALL_LIMIT written: nothing new launches)"""
    idx, mem, ns, out, script, args = j
    assert script in ("cert_driver.py", "thr_driver.py", "s1drv/s1drv.py"), script
    fix_partial(out)
    s = ncomplete(out)
    if script == "s1drv/s1drv.py":                         # TREE K q L R Rm mband FRAME TARGETS NSAMP SEED OUT ...
        q, L, R, frame, tg, seed = float(args[2]), int(args[3]), int(args[4]), args[7], args[8].split(","), int(args[10])
        rec = {"q": q, "L": L, "R": R, "frame": frame, "targets": tg, "seed": seed, "s": s, "stalled": True,
               "per_target": [{"type": t, "flag": True, "long": True} for t in tg]}   # bad for every open target
    else:
        a = args[2:] if script == "thr_driver.py" else args    # thr_driver.py TREE K, then cert_driver's arguments
        q, L, R, seed, btype = float(a[0]), int(a[1]), int(a[2]), int(a[6]), a[9]
        rec = {"q": q, "L": L, "R": R, "type": btype, "seed": seed, "s": s, "stalled": True, "flag": True}
    with open(out, "a") as f:
        f.write(json.dumps(rec) + "\n")
        f.flush(); os.fsync(f.fileno())
    with open(attempts_file(out), "a") as f:
        f.write(f"{now()} STALL {s}\n")
    with open("res_c105/stall_lines.log", "a") as f:
        f.write(f"{now()} {out} L={L} seed={seed} s={s}\n")
    print(f"[sched2] STALL LINE: {out} s={s} (3 failed attempts without a record); the job continues", flush=True)
    if n_stall_lines() >= STALL_STOP_N:
        with open("res_c105/STALL_LIMIT", "a") as f:
            f.write(f"{now()} {out} s={s}: stall line number {n_stall_lines()} on this box (written); nothing new launches\n")
        print(f"[sched2] STALL_LIMIT: stall line number {n_stall_lines()} on this box; nothing new launches", flush=True)
        return False
    return True


FRAME_TARGETS = {b"bulk": [b"bulk"], b"L": [b"L0", b"L1", b"L2", b"bulk"], b"R": [b"R0", b"R1", b"R2", b"bulk"]}


def registered(line):
    """the registered form of a dealt job line: a side-frame line (s1drv/s1drv.py) may carry an ordered, non-empty subset
    of its frame's targets; its registered line carries the full list. Any other line is its own registered form; a
    malformed targets field gives a form no registered list holds."""
    t = line.split(b" ")
    if len(t) > 12 and t[3] == b"s1drv/s1drv.py":
        full = FRAME_TARGETS.get(t[11])
        sub = t[12].split(b",")
        if full is None or not sub or sub != [x for x in full if x in sub] or len(set(sub)) != len(sub):
            return b"MALFORMED " + line
        t[12] = b",".join(full)
        return b" ".join(t)
    return line


def main():
    jf, nw, cap, prefix = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), sys.argv[4]
    floor = float(sys.argv[5]) if len(sys.argv) > 5 else 20.0
    maxsec = float(sys.argv[6]) if len(sys.argv) > 6 else 36000.0
    smax = float(sys.argv[7]) if len(sys.argv) > 7 else 0.0        # sample watchdog: no-progress limit (0: off)
    rmax = float(sys.argv[8]) if len(sys.argv) > 8 else smax       # ... for a rerun of a sample that had its full limit
    allowed = None
    if len(sys.argv) > 9:
        with open(sys.argv[9], "rb") as f:
            allowed = set(f.read().split(b"\n"))                # the registered job lines (without newlines)
    assert 5 <= len(sys.argv) <= 10, "usage: sched_c105.py JOBS NW CAP_GB UNIT_PREFIX [FLOOR] [JOB_MAXSEC] [SAMPLE_MAXSEC] [RERUN_MAXSEC] [JOBS_ALL]"
    noscope = os.environ.get("SCHED2_NOSCOPE") == "1"            # local logic test only (no scopes)
    jobs, nread, alien = [], [0], [False]

    def read_new():
        """job lines appended since the last read (newline-terminated lines only; a line index is its line number)"""
        new = []
        try:
            with open(jf, "rb") as f:
                b = f.read()
        except FileNotFoundError:
            return new
        lines = b.split(b"\n")[:-1]                               # complete lines only
        for i in range(nread[0], len(lines)):
            if allowed is not None and registered(lines[i]) not in allowed:
                alien[0] = True
                with open("res_c105/QUEUE_ALIEN", "a") as f:
                    f.write(f"{now()} line {i} is not in the registered job list: {lines[i][:200].decode(errors='replace')}\n")
                print(f"[sched2] QUEUE ALIEN: job line {i} is not in the registered list; nothing new launches", flush=True)
                nread[0] = len(lines)
                jobs.extend(new)
                return new
            t = lines[i].decode().split()
            if t:
                new.append((i, float(t[0]), int(t[1]), t[2], t[3], t[4:]))
        nread[0] = len(lines)
        jobs.extend(new)
        return new

    read_new()
    os.makedirs("res_c105/logs", exist_ok=True)
    os.makedirs("res_c105/attempts", exist_ok=True)
    kf_old = sorted(f for f in os.listdir("res_c105") if f.startswith("KIT_FAULT_"))
    if kf_old:
        print(f"[sched2] REFUSED: kit fault(s) {kf_old} unresolved: the run is stopped for a report (g8)", flush=True)
        sys.exit(5)
    uid, gid = os.getuid(), os.getgid()
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
               RAYON_NUM_THREADS="1", OPENBLAS_CORETYPE="REDACTED_BLAS_KERNEL", S3P_MARG="ndr16", S3P_NO_MWPM="1",
               PYTHONDONTWRITEBYTECODE="1")
    halted = os.path.exists("res_c105/STALL_LIMIT")
    pending, done = [], set()

    def admit(j):
        nonlocal halted
        while ncomplete(j[3]) < j[2] and (fails_at(j[3], ncomplete(j[3])) >= 3 or rerun_stalled(j[3], ncomplete(j[3]))):
            halted = (not stall_line(j)) or halted                # a stall line due when the last run ended (never withheld)
        if ncomplete(j[3]) < j[2]:
            pending.append(j)
        else:
            done.add(j[0])

    def closed():
        return os.path.exists("res_c105/QUEUE_CLOSED")

    def status(final=False):
        st = dict(t=now(), final=final, running=[[r[2][0], r[2][3], r[1]] for r in running],
                  pending=[j[0] for j in pending], done=sorted(done), jobs=len(jobs), used_gb=sum(r[1] for r in running),
                  nw=nw, cap=cap, halted=halted, kitfault=kitfault, alien=alien[0], closed=closed())
        tmp = "res_c105/status.json.tmp"
        with open(tmp, "w") as f:
            json.dump(st, f)
        os.replace(tmp, "res_c105/status.json")

    for j in jobs:
        admit(j)
    running, nfail = [], 0
    print(f"[sched2] {now()} {len(jobs)} jobs, {len(pending)} pending, NW={nw}, CAP={cap} GB, disk floor {floor} GiB, "
          f"job cap {maxsec:.0f} s, sample cap {smax:.0f} s, rerun cap {rmax:.0f} s, free {free_bytes('.') / 2**30:.1f} GiB" + (" STALL_LIMIT: nothing launches" if halted else ""),
          flush=True)
    if free_bytes(".") < floor * 2**30:
        print("[sched2] REFUSED: free space below the floor", flush=True)
        sys.exit(3)
    last = 0.0
    kitfault = False
    last_st = 0.0
    while True:
        for j in read_new():
            admit(j)
        if not (((pending or not closed()) and not halted and not kitfault and not alien[0]) or running):
            extra = read_new()                                    # lines pushed just before QUEUE_CLOSED: never lost
            for j in extra:
                admit(j)
            if not extra:
                break
            continue
        for r in running[:]:
            p, mem, j, t0, n0, unit, wd = r
            why = None
            if p.poll() is None and time.time() - t0 > maxsec:
                why = f"running {time.time() - t0:.0f} s > {maxsec:.0f} s (job watchdog)"
            elif p.poll() is None and wd[6] > 0:
                sz = fsize(j[3])
                if sz != wd[5]:
                    wd[5] = sz
                    nn = ncomplete(j[3])
                    if nn > wd[2]:
                        wd[2], wd[3] = nn, time.time()
                        wd[6], wd[8] = wd[7], False                # a rerun past its sample: the full limit again
                if time.time() - wd[3] > wd[6]:
                    why = (f"no new record for {time.time() - wd[3]:.0f} s > {wd[6]:.0f} s ("
                           + ("rerun" if wd[8] else "sample") + " watchdog)")
                    wd[4] = True
            if why:
                msg = f"{now()} job {j[0]} {j[3]} unit {unit} {why}, records {n0} -> {ncomplete(j[3])}: stopped"
                print(f"[sched2] WATCHDOG: {msg}", flush=True)
                with open("res_c105/watchdog.log", "a") as f:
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
                if p.returncode == 0 and ncomplete(j[3]) >= j[2]:
                    done.add(j[0])
                if p.returncode != 0:
                    nfail += 1
                    n1 = ncomplete(j[3])
                    kf = None if wd[0] else kit_fault(os.path.join("res_c105/logs", os.path.basename(j[3]) + ".log"), wd[1])
                    tag = ((f" rerun_watchdog={wd[6]:.0f}" if wd[8] else f" sample_watchdog={wd[6]:.0f}") if wd[4] else
                           " watchdog" if wd[0] else "") + \
                          (" kit_fault=" + kf.replace(" ", "_") if kf else "")
                    with open(attempts_file(j[3]), "a") as f:
                        f.write(f"{now()} {n0} {n1} rc={p.returncode} mem={mem:g}G{tag}\n")
                    print(f"[sched2] FAIL rc={p.returncode} job {j[0]} {j[3]} (records {n0} -> {n1}, MemoryMax {mem:g}G){tag}", flush=True)
                    if kf:                                        # g8: a kit fault, never a hard sample
                        kitfault = True
                        with open(f"res_c105/KIT_FAULT_{os.path.basename(j[3])}", "a") as f:
                            f.write(f"{now()} rc={p.returncode} records {n0} -> {n1}: {kf} (REDACTED_NAME g8: a kit fault, not a hard sample)\n")
                        print(f"[sched2] KIT FAULT ({kf}) job {j[0]} {j[3]}: launching nothing new, the run stops for a report", flush=True)
                        pending.clear()
                        continue
                    while ncomplete(j[3]) < j[2] and (fails_at(j[3], ncomplete(j[3])) >= 3 or rerun_stalled(j[3], ncomplete(j[3]))):
                        halted = (not stall_line(j)) or halted    # written even when halted: never withheld
                    if ncomplete(j[3]) < j[2]:
                        pending.insert(0, j)                      # rerun at once, same seeds
        used = sum(r[1] for r in running)
        disk_ok = free_bytes(".") >= floor * 2**30
        started = disk_ok and not halted and not kitfault and not alien[0]
        while started:
            started = False
            for j in pending:
                if len(running) >= nw:
                    break
                idx, mem0, ns, out, script, args = j
                k = fails_at(out, ncomplete(out)) if os.path.exists(attempts_file(out)) else 0
                mem = math.ceil(mem0 * 1.5 ** min(k, 2))
                if used + mem <= cap:
                    fix_partial(out)                              # a killed or preempted run can leave a partial line
                    n0 = ncomplete(out)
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
                    logp = os.path.join("res_c105/logs", os.path.basename(out) + ".log")
                    off = os.path.getsize(logp) if os.path.exists(logp) else 0
                    with open(logp, "a") as log:
                        p = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, start_new_session=noscope)
                    rer = rerun_at(out, n0)                     # wd: fired, log offset, last count, its time, sample
                    running.append((p, mem, j, time.time(), n0, unit,   # watchdog fired, last size, limit, full, rerun
                                    [False, off, n0, time.time(), False, fsize(out), rmax if rer else smax, smax, rer]))
                    used += mem
                    pending.remove(j)
                    started = True
                    break
        if time.time() - last > 300:
            last = time.time()
            print(f"[sched2] {time.strftime('%H:%M:%S', time.gmtime())}Z running {len(running)} (mem {used:.0f} GB) "
                  f"pending {len(pending)} failed {nfail} free {free_bytes('.') / 2**30:.1f} GiB"
                  + ("" if disk_ok else " DISK FLOOR: not launching") + (" STALL_LIMIT: not launching" if halted else "")
                  + (" KIT FAULT: not launching" if kitfault else ""),
                  flush=True)
        if time.time() - last_st > STATUS_S:
            last_st = time.time()
            status()
        time.sleep(2)
    status(final=True)
    print(f"[sched2] done {now()} failed {nfail}, stall lines {n_stall_lines()}" + (", STALL_LIMIT" if halted else "")
          + (", KIT FAULT: stopped for a report" if kitfault else ""), flush=True)
    if kitfault:
        sys.exit(5)
    if alien[0]:
        sys.exit(8)


if __name__ == "__main__":
    main()
