"""V5 for the fast path's engine: exact window marginals by nd_kw_c.nd_marginals (registered call: leaves 16, real gauge,
no log det) vs the positive transfer matrix (win_tm.lnZ_tm with the edge pinned), on the windows of test_v5.py (up to
17 x 17, q = .095/.10/.103, closed left side included, same rng); also checks P_c == nd_kw's real-gauge P bitwise."""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dual_rect import RectKW, window_cutmult, boundary
from nd_kw import nd_marginals
import nd_kw_c
from win_tm import lnZ_tm
rng = np.random.default_rng(8)
worst = 0; allsame = True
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
    Pzr, _, _ = nd_marginals(kw, te, 16, want_logdet=False, real=True)
    Pzc, imc, _ = nd_kw_c.nd_marginals(kw, te, 16, want_logdet=False, real=True)
    same = Pzc.tobytes() == Pzr.tobytes()
    allsame &= same
    Pxc = np.where(np.concatenate([E, par]), 1 - Pzc, Pzc)
    lz = lnZ_tm(n, n, cm, D, q)[0]
    ks = rng.choice(kw.mb, nedge, replace=False)
    err = 0
    for k in ks:
        x0, y0 = divmod(int(kw.eu[k]), n); x1, y1 = divmod(int(kw.ev[k]), n)
        key = ('h', x0, y0) if y0 == y1 else ('v', x0, y0)
        l1 = lnZ_tm(n, n, cm, D, q, pin_b={key: 1})[0]
        err = max(err, abs(np.exp(l1 - lz) - Pxc[k]))
    worst = max(worst, err)
    print(f"n={n} q={q} closed-left={closed}: {nedge} bulk edges, max |P_c - P_tm| = {err:.1e}; P_c == P_nd(real, 16) bitwise: {same}")
print("V5c worst", worst, "all bitwise", allsame)
