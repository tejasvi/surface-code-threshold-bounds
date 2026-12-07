"""V5r2 of the q = .104 certificate (C-V5r2, REG_q104 Sec. 5 and 8): q = .103's cert103/c103/vsuite/test_v5r2.py with its
q = .103 window at q = .104 (the line marked below); everything else as there.
V5 for code_r2's engine (the counterpart of the tree's test_v5c.py, which tests the C path's nd_kw_c; REDACTED_NAME B4.76):
exact window marginals by nd_kw_cskew3r.nd_marginals (the registered call: leaves 16, real gauge, no log det) against the
positive transfer matrix (win_tm.lnZ_tm with the edge pinned), on test_v5c.py's windows (up to 17 x 17, q = .095 / .10 /
.104, closed left side included, the same rng and draws); since the skew-symmetric form need not be bitwise equal to
nd_kw's real-gauge P, it reports max |P_r2 - P_nd(real, 16)| per window instead of the bitwise check.  Run through the
tree's vrun_r2.py T (its trailer reports the cskew3r calls and max |r_d|).
usage: vrun_r2.py T /abs/path/test_v5r2_c104.py"""
import sys, os
import numpy as np
from dual_rect import RectKW, window_cutmult, boundary
from nd_kw import nd_marginals
import nd_kw_cskew3r
from win_tm import lnZ_tm
rng = np.random.default_rng(8)
worst = 0; worst_nd = 0
for n, q, nedge, closed in [(9, .10, 40, 0), (13, .095, 30, 0), (17, .104, 16, 0), (17, .10, 16, 0), (13, .10, 30, 1), (17, .10, 16, 1)]:   # q = .104 (was .103)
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
    Pz2, _, _ = nd_kw_cskew3r.nd_marginals(kw, te, 16, want_logdet=False, real=True)
    dnd = float(np.max(np.abs(Pz2 - Pzr)))
    worst_nd = max(worst_nd, dnd)
    Px2 = np.where(np.concatenate([E, par]), 1 - Pz2, Pz2)
    lz = lnZ_tm(n, n, cm, D, q)[0]
    ks = rng.choice(kw.mb, nedge, replace=False)
    err = 0
    for k in ks:
        x0, y0 = divmod(int(kw.eu[k]), n); x1, y1 = divmod(int(kw.ev[k]), n)
        key = ('h', x0, y0) if y0 == y1 else ('v', x0, y0)
        l1 = lnZ_tm(n, n, cm, D, q, pin_b={key: 1})[0]
        err = max(err, abs(np.exp(l1 - lz) - Px2[k]))
    worst = max(worst, err)
    print(f"n={n} q={q} closed-left={closed}: {nedge} bulk edges, max |P_r2 - P_tm| = {err:.1e}; max |P_r2 - P_nd(real, 16)| = {dnd:.1e}")
print("V5r2 worst", worst, "max |P_r2 - P_nd|", worst_nd)
