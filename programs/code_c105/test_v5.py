"""V5 (performance check, template Sec 5): exact window marginals P(e in X | D) by nd_kw.nd_marginals vs the positive
transfer matrix (win_tm.lnZ_tm with the edge pinned), on windows up to 17 x 17 at q = .095/.10/.103, random E."""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dual_rect import RectKW, window_cutmult, boundary
from nd_kw import nd_marginals
from win_tm import lnZ_tm
rng = np.random.default_rng(8)
worst = 0
for n, q, nedge, closed in [(9, .10, 40, 0), (13, .095, 30, 0), (17, .103, 16, 0), (17, .10, 16, 0), (13, .10, 30, 1), (17, .10, 16, 1)]:
    kw = RectKW(n, n); cm = window_cutmult(n, n)
    if closed:
        cm[0, :] -= 1          # smooth code boundary on the left: no cut edges there
    cmp_ = cm[kw.pvx, kw.pvy]
    E = rng.random(kw.mb) < q
    Ec = np.zeros((n, n), np.int64)
    for i in range(kw.P):
        x, y = kw.pvx[i], kw.pvy[i]
        Ec[x, y] = sum(int(rng.random() < q) << j for j in range(cm[x, y]))
    D = boundary(kw, E, Ec, n, n)
    par = np.array([bin(int(Ec[kw.pvx[i], kw.pvy[i]])).count("1") % 2 == 1 for i in range(kw.P)])
    te = kw.te(q, E, par, cmp_)
    Pz, im, _ = nd_marginals(kw, te, 8)
    Pzr, _, _ = nd_marginals(kw, te, 16, want_logdet=False, real=True)     # registered setting (real gauge, leaves 16)
    Px = np.where(np.concatenate([E, par]), 1 - Pz, Pz)
    Pxr = np.where(np.concatenate([E, par]), 1 - Pzr, Pzr)
    lz = lnZ_tm(n, n, cm, D, q)[0]
    ks = rng.choice(kw.mb, nedge, replace=False)
    err = 0; errr = 0
    for k in ks:
        x0, y0 = divmod(int(kw.eu[k]), n); x1, y1 = divmod(int(kw.ev[k]), n)
        key = ('h', x0, y0) if y0 == y1 else ('v', x0, y0)
        l1 = lnZ_tm(n, n, cm, D, q, pin_b={key: 1})[0]
        err = max(err, abs(np.exp(l1 - lz) - Px[k]))
        errr = max(errr, abs(np.exp(l1 - lz) - Pxr[k]))
    worst = max(worst, err, errr)
    print(f"n={n} q={q} closed-left={closed}: {nedge} bulk edges, max |P_nd - P_tm| = {err:.1e} (complex, leaves 8), "
          f"{errr:.1e} (real gauge, leaves 16), |Im g| {im:.1e}")
print("V5 worst", worst)
