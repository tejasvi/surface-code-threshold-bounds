"""Replay of one certificate sample from its seed (REG_q102_D6_v1 Sec. 6, 7: bad samples are replayed on a second box;
the full-record subset is spot-checked): the chunk's stream default_rng(seed) with E drawn for s' = 0 .. s, decoding only
sample s, then the lean record exactly as cert_driver.py writes it (cert_driver.activate / patch / record, same engine).
With CHUNKFILE, compare with its stored record s: every lean field except the timings t_pw and maxrss_mb must be equal
(events, c0sha and, under code_r2, rmax_w); prints MATCH or MISMATCH and exits 0 / 3.
usage: replay_q.py q L R Rm mband seed s btype [ENG=nd_kw_c] [CHUNKFILE]   (env S3P_NO_MWPM=1, as the driver)"""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import numpy as np
import cert_driver as cd
q, L, R, Rm, mb, seed, s = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7])
btype = sys.argv[8]
cd.activate(sys.argv[9] if len(sys.argv) > 9 else "nd_kw_c")
P = cd.patch(q, L, R, Rm, mb, btype)
rng = np.random.default_rng(seed)
for i in range(s + 1):
    E = P.sample_errors(rng, q)
rec = cd.record(P, E, q, L, R, Rm, mb, btype, seed, s)[0]
print(json.dumps(rec), flush=True)
if len(sys.argv) > 10:
    with open(sys.argv[10]) as f:
        old = [json.loads(l) for l in f][s]
    bad = [k for k in rec if k not in ("t_pw", "maxrss_mb") and old.get(k) != rec[k]]
    print("MATCH" if not bad else f"MISMATCH {bad}", f"type {btype} seed {seed} s {s}")
    sys.exit(0 if not bad else 3)
