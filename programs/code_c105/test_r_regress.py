"""Regression of the generic-R S3' (post3r.S3pR on wdcore_r.PatchR) against the registered post3.S3p for R < L: same
patch box, edge arrays and canonical window graphs, and BITWISE-identical PyMatching weights, stage-1 outputs and block
events on the same error stream, for the five types of S3.
python test_r_regress.py q "L:R ..." nsamp seed"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from post3 import S3p
from post3r import S3pR
q = float(sys.argv[1]); cfgs = [tuple(map(int, s.split(":"))) for s in sys.argv[2].split()]
ns, seed = int(sys.argv[3]), int(sys.argv[4])
bad = 0; tot = 0
for L, R in cfgs:
    for bt in ("bulk", "L0", "L1", "R0", "R1"):
        A = S3p(L, R, R, R + 1, q, bt); B = S3pR(L, R, R, R + 1, q, bt)
        geo = ((A.x_lo, A.x_hi, A.y_lo, A.y_hi, A.cx, A.cy) == (B.x_lo, B.x_hi, B.y_lo, B.y_hi, B.cx, B.cy)
               and np.array_equal(A.ex, B.ex) and np.array_equal(A.ey, B.ey) and np.array_equal(A.ed, B.ed)
               and sorted(A.n1) == sorted(B.n1)
               and all(np.array_equal(A.windows[k]["fids"], B.windows[k]["fids"]) for k in A.n1))
        r1 = np.random.default_rng(seed); r2 = np.random.default_rng(seed)
        same = geo
        for s in range(ns):
            E1 = A.sample_errors(r1, q); E2 = B.sample_errors(r2, q)
            same &= np.array_equal(E1, E2)
            D = A.syndrome(E1)
            C1, _ = A.committed_pw(E1, D); C2, _ = B.committed_pw(E2, D)
            same &= np.array_equal(C1, C2) and A.events(E1, C1) == B.events(E2, C2)
            same &= all(np.array_equal(A.last_w[k], B.last_w[k]) for k in A.last_w)
            same &= all(np.array_equal(np.asarray(A.last_outs[k]), np.asarray(B.last_outs[k])) for k in A.last_outs)
        tot += 1; bad += not same
        print(f"L={L} R={R} {bt}: geometry {'same' if geo else 'DIFFERENT'}, {ns} samples bitwise {'identical' if same else 'MISMATCH'}", flush=True)
print(f"regression: {bad} mismatching configurations of {tot}")
