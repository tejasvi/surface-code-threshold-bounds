"""REDACTED_NAME T1 check for nd_kw_c (C numeric phase): vs REDACTED_NAME's nd_kw and nd_kw_fast, real gauge, leaves 16 and 32:
P and max|Im g| BITWISE equal on random couplings (q .10/.103, odd n closed side); interleaved timing.
python test_c.py n1,n2,... reps"""
import sys, os, time, hashlib
import numpy as np
W = os.environ.get("PWB_SNAP", "REDACTED_PATH")
sys.path.insert(0, W)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dual_rect import RectKW, window_cutmult
import nd_kw, nd_kw_fast as fast, nd_kw_c as cc
PC = time.perf_counter
sizes = [int(x) for x in sys.argv[1].split(",")]; reps = int(sys.argv[2])
for name, path in (("nd_kw", nd_kw.__file__), ("fast", fast.__file__), ("c", cc.__file__),
                   ("libndkw.so", os.path.join(os.path.dirname(cc.__file__), "libndkw.so"))):
    print(name, hashlib.sha256(open(path, "rb").read()).hexdigest()[:8])
rng = np.random.default_rng(14)
allok = True
for n in sizes:
    for q in (0.10, 0.103):
        kwA, kwB, kwC = RectKW(n, n), RectKW(n, n), RectKW(n, n)
        cm = window_cutmult(n, n); cm[0, :] -= (n % 2)
        cmp_ = cm[kwA.pvx, kwA.pvy]
        for lc in (16, 32):
            tA = tB = tC = 0.0
            for r in range(reps + 1):
                te = kwA.te(q, rng.random(kwA.mb) < q, (rng.random(kwA.P) < q) & (cmp_ > 0), cmp_)
                t0 = PC(); P1, i1, _ = nd_kw.nd_marginals(kwA, te, lc, want_logdet=False, real=True); t1 = PC()
                P2, i2, _ = fast.nd_marginals(kwB, te, lc, want_logdet=False, real=True); t2 = PC()
                P3, i3, _ = cc.nd_marginals(kwC, te, lc, want_logdet=False, real=True); t3 = PC()
                ok = np.array_equal(P1, P2) and np.array_equal(P1, P3) and i1 == i2 == i3
                allok &= ok
                if r > 0:
                    tA += t1 - t0; tB += t2 - t1; tC += t3 - t2
                if not ok:
                    print(f"  MISMATCH n={n} q={q} lc={lc} rep {r}: max|P3-P1| {np.max(np.abs(P3 - P1)):.2e}", flush=True)
            if reps:
                print(f"n={n} q={q} lc={lc}: nd_kw {tA:.3f}s fast {tB:.3f}s c {tC:.3f}s; c speedup vs nd_kw {tA / tC:.2f}, "
                      f"vs fast {tB / tC:.2f}", flush=True)
print("ALL BITWISE IDENTICAL" if allok else "MISMATCH")
