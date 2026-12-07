"""(generic R: post3r.S3pR) V2 translation covariance (template Sec 5): for random error patterns that are L-periodic in x and y on the patch,
the S3' stage-1 outputs of the 9 windows of N_1(c), in block-relative coordinates, must coincide exactly.
python v2_translate.py q L R Rm mband ntrials seed"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from post3r import S3pR as S3p
q, L, R, Rm, mb, nt, seed = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7])
P = S3p(L, R, Rm, mb, q)
rng = np.random.default_rng(seed)
bad = 0
for t in range(nt):
    tab = rng.random((2, L, L)) < q
    E = tab[P.ed, P.ex % L, P.ey % L].astype(np.uint8)
    D = P.syndrome(E)
    P.committed_pw(E, D)
    rel = {}
    for (a, b), fid in P.last_outs.items():
        rel[(a, b)] = sorted(zip((P.ex[fid] - a * L).tolist(), (P.ey[fid] - b * L).tolist(), P.ed[fid].tolist()))
    ref = rel[(P.cx, P.cy)]
    diff = [k for k, v in rel.items() if v != ref]
    bad += bool(diff)
    print(t, "windows", len(rel), "edges", len(ref), "mismatch", diff)
print("V2 mismatching trials:", bad, "of", nt)
