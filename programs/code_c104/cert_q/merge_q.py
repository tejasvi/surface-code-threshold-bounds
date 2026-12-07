"""Merge the pulled per-box result dirs of the q = .102 certificate into one directory for the analysis (REG_q102_D6_v1
Sec. 6, 7).  Every complete record line of every cert_<type>_c<chunk>.jsonl is read (a partial last line is ignored);
a chunk present in more than one dir (a rerun on a replacement box) must agree on every lean field except t_pw and
maxrss_mb wherever both copies hold that s (Sec. 6: a repeated (seed, s) must match byte for byte in its events and c0sha,
otherwise the run stops for a determinism review).  The copy with the most records is written to OUTDIR (complete lines
only; an existing different file there is refused).  The run records of each dir (watchdog.log, attempts/*.txt and
STALLED_* written by cert_q/sched_q.py) are copied to OUTDIR/run_records/<index>_<dir name>/ for the report (they do
not enter the acceptance).  Exit 0 if no disagreement, 8 otherwise.
usage: merge_q.py OUTDIR BOXDIR..."""
import sys, os, glob, json, shutil
out, dirs = sys.argv[1], sys.argv[2:]
os.makedirs(out, exist_ok=True)
copies = {}
for d in dirs:
    for p in sorted(glob.glob(os.path.join(d, "cert_*_c*.jsonl"))):
        with open(p, "rb") as f:
            b = f.read()
        copies.setdefault(os.path.basename(p), []).append((d, b[:b.rfind(b"\n") + 1].splitlines(keepends=True)))
skip = {"t_pw", "maxrss_mb"}
bad, written, same = 0, 0, 0
for name, cs in sorted(copies.items()):
    recs = [[json.loads(l) for l in lines] for _, lines in cs]
    for i in range(1, len(cs)):
        for x, y in zip(recs[0], recs[i]):
            if {k: v for k, v in x.items() if k not in skip} != {k: v for k, v in y.items() if k not in skip}:
                bad += 1
                print(f"DISAGREEMENT {name} s={x.get('s')}: {cs[0][0]} vs {cs[i][0]}")
    best = max(cs, key=lambda c: len(c[1]))[1]
    data = b"".join(best)
    p = os.path.join(out, name)
    if os.path.exists(p):
        if open(p, "rb").read() != data:
            bad += 1
            print("REFUSED (different file exists)", p)
        else:
            same += 1
        continue
    with open(p, "xb") as f:
        f.write(data)
    written += 1
nrec = 0
for i, d in enumerate(dirs):
    recs = [p for p in [os.path.join(d, "watchdog.log")] + glob.glob(os.path.join(d, "attempts", "*.txt")) +
            glob.glob(os.path.join(d, "STALLED_*")) if os.path.isfile(p)]
    for p in recs:
        q = os.path.join(out, "run_records", f"{i:02d}_{os.path.basename(os.path.normpath(d))}", os.path.relpath(p, d))
        os.makedirs(os.path.dirname(q), exist_ok=True)
        shutil.copyfile(p, q)
        nrec += 1
print(f"merge: {len(copies)} chunk files from {len(dirs)} dirs, {written} written, {same} already present, {nrec} run-record files, "
      f"{sum(len(c) > 1 for c in copies.values())} with copies on > 1 box, disagreements {bad}")
sys.exit(0 if bad == 0 else 8)
