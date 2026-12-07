"""REDACTED_NAME's nd_kw_fast vs the registered nd_kw (code_v3) at the registered arguments (16, want_logdet False, real True):
P and max|Im g| must be bitwise identical; windows with a closed side included; sizes up to the production n."""
import sys, os, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dual_rect import RectKW, window_cutmult
import nd_kw, nd_kw_fast
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 9)
for n in [int(v) for v in sys.argv[1].split(",")]:
    kw1 = RectKW(n, n); kw2 = RectKW(n, n)
    cm = window_cutmult(n, n); cm[0, :] -= (n % 2)
    cmp_ = cm[kw1.pvx, kw1.pvy]
    for tr in range(2 if n < 400 else 1):
        q = 0.10
        c0b = rng.random(kw1.mb) < q; c0c = (rng.random(kw1.P) < q) & (cmp_ > 0)
        te = kw1.te(q, c0b, c0c, cmp_)
        t0 = time.time(); P1, i1, _ = nd_kw.nd_marginals(kw1, te, 16, want_logdet=False, real=True); t1 = time.time()
        P2, i2, _ = nd_kw_fast.nd_marginals(kw2, te, 16, want_logdet=False, real=True); t2 = time.time()
        print(f"n={n} tr{tr}: bitwise {np.array_equal(P1, P2) and i1 == i2}  t(nd_kw, incl. setup on tr0) {t1-t0:.1f}s  t(fast) {t2-t1:.1f}s", flush=True)
