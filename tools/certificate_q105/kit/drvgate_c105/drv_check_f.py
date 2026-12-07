"""Check of the frames driver gate (kit/drvgate_c105/drv_gate_f.sh; REDACTED_NAME desk, written by successor REDACTED_NAME; the pin's
cert_q/drv_check_q.py for S1's joint driver s1drv/s1drv.py, RUNNER_FORMS_c105_v1.md R4). Reads, for the seven job kinds
bulk-only, L-full, L-riderless, L-union (L2,bulk), R-full, R-riderless, R-union (R2,bulk) with seeds 9,480,000,000 + 1000 x
job-kind index (REDACTED_NAME's driver-gate ledger range): DIR/k3_<kind>.jsonl and DIR/k1_<kind>.jsonl (3 records each, K 3 and
K 1 on the same seed), and DIR/rsA.jsonl, DIR/rsB.jsonl (L-full, seed 9,480,100,000: 3 samples in one process against 1
sample, then a fresh process resuming to 3 by line count). Writes DIR/DRV_GATE.txt: the notes, then one line
  drv gate q=Q L=.. R=.. engine ENG kind frames: equivalence a/b, resume c/2, peak maxrss P MB -> memory_max_gb M;
  per job kind <kind>:<peak MB> ...: PASS|FAIL
PASS iff every file holds samples 0, 1, 2 of its frame, targets, seed, engine and the registered q, L, R (no stall line);
each K 3 record equals its K 1 record on every field but t_pw and maxrss_mb (equivalence = the count of equal pairs over
21); records 1 and 2 of rsA and rsB are equal on every field but t_pw and maxrss_mb (resume 2/2). M = ceil(1.25 P / 1024).
usage: drv_check_f.py DIR Q L R ENG"""
import sys, os, json, math

d, Q, L, R, eng = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
JK = [("bulk-only", "bulk", ["bulk"]), ("L-full", "L", ["L0", "L1", "L2", "bulk"]), ("L-riderless", "L", ["L0", "L1", "L2"]),
      ("L-union", "L", ["L2", "bulk"]), ("R-full", "R", ["R0", "R1", "R2", "bulk"]), ("R-riderless", "R", ["R0", "R1", "R2"]),
      ("R-union", "R", ["R2", "bulk"])]
skip = {"t_pw", "maxrss_mb"}
lean = lambda r: {k: v for k, v in r.items() if k not in skip}  # noqa: E731


def load(p):
    if not os.path.exists(p):
        return []
    with open(p) as f:
        return [json.loads(l) for l in f if l.strip()]


def fits(rs, fr, tg, seed, n):
    return [r.get("s") for r in rs] == list(range(n)) and all(
        r.get("frame") == fr and r.get("targets") == tg and r.get("seed") == seed and r.get("eng") == eng and
        abs(r.get("q", -1) - Q) < 1e-12 and r.get("L") == L and r.get("R") == R and not r.get("stalled") for r in rs)


ok, notes, neq, ntot, peak = True, [], 0, 0, {}
for i, (nm, fr, tg) in enumerate(JK):
    s0 = 9_480_000_000 + 1000 * i
    k3, k1 = load(f"{d}/k3_{nm}.jsonl"), load(f"{d}/k1_{nm}.jsonl")
    for which, rs in (("k3", k3), ("k1", k1)):
        if not fits(rs, fr, tg, s0, 3):
            ok = False; notes.append(f"{which}_{nm}: {len(rs)} records, incomplete or inconsistent")
    for s in range(3):
        ntot += 1
        same = len(k3) > s and len(k1) > s and lean(k3[s]) == lean(k1[s])
        neq += same
        if not same:
            ok = False; notes.append(f"equivalence {nm} s={s}: K 3 and K 1 differ")
    peak[nm] = max([0] + [int(r.get("maxrss_mb", 0)) for r in k3 + k1])
rsA, rsB = load(f"{d}/rsA.jsonl"), load(f"{d}/rsB.jsonl")
nrs = sum(1 for s in (1, 2) if len(rsA) > s and len(rsB) > s and lean(rsA[s]) == lean(rsB[s]))
if not (fits(rsA, "L", JK[1][2], 9_480_100_000, 3) and fits(rsB, "L", JK[1][2], 9_480_100_000, 3) and nrs == 2):
    ok = False; notes.append(f"resume: rsA {len(rsA)}, rsB {len(rsB)} records, {nrs}/2 equal")
P = max(peak.values())
M = max(1, math.ceil(1.25 * P / 1024))
per = " ".join(f"{nm}:{peak[nm]}" for nm, _, _ in JK)
line = (f"drv gate q={Q:g} L={L} R={R} engine {eng} kind frames: equivalence {neq}/{ntot}, resume {nrs}/2, peak maxrss {P} MB "
        f"-> memory_max_gb {M}; per job kind {per}: {'PASS' if ok else 'FAIL'}")
with open(f"{d}/DRV_GATE.txt", "w") as f:
    f.write("".join(n + "\n" for n in notes) + line + "\n")
print(*notes, line, sep="\n")
sys.exit(0 if ok else 3)
