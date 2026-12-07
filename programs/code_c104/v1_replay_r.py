"""(generic R: post3r.S3pR) V1 determinism replay (template Sec 5): decode nsamp samples with S3' stage 1 and print, per sample, the sha256 of
the stage-1 output edge sets of all 9 windows of N_1(c) (canonical patch edge ids, windows in N_1 order) together
with the block events.  Run twice (separate processes, same or second machine) and diff the outputs bitwise.
python v1_replay.py q L R Rm mband nsamp seed"""
import sys, os, hashlib, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from post3r import S3pR as S3p
q, L, R, Rm, mb, ns, seed = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7])
P = S3p(L, R, Rm, mb, q)
rng = np.random.default_rng(seed)
for s in range(ns):
    E = P.sample_errors(rng, q)
    D = P.syndrome(E)
    C, im = P.committed_pw(E, D)
    h = hashlib.sha256()
    for key in P.n1:
        h.update(np.asarray(P.last_outs[key], np.int64).tobytes()); h.update(b"|")
    ev = P.events(E, C)
    print(s, h.hexdigest(), json.dumps(ev, sort_keys=True))
