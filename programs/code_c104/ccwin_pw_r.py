"""(generic R: compared with post3r.S3pR) V3 for S3' (template Sec 5): an INDEPENDENT implementation of the S3' stage 1 on ccwin's relative window graph
(REDACTED_NAME/src/ccwin.py), with marginals from post_window.DualWindowN (its own Kac-Ward construction, sparse LU and one
column solve per edge) and a PyMatching graph built edge by edge as in ccwin.  Compared per sample with post3.S3p
(wdcore canonical graph + nested-dissection marginals) on identical error streams: block events and the 9 committed
edge sets must coincide.
python ccwin_pw.py q L R Rm mband nsamp seed"""
import sys, os
import numpy as np
import pymatching
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "REDACTED_PATH/src")
import ccwin
from post_window import DualWindowN
from post3r import S3pR as S3p

CLIP, TIE = 30.0, 1e-3


class PWWindow:
    def __init__(self, L, R, Rm, mband, q, wtab):
        self.L, self.R, self.Rm, self.mband, self.q = L, R, Rm, mband, q
        self.wg = ccwin.WindowGraph(L, R, wtab)
        Wd = self.wg.Wd
        self.wq = float(np.log((1 - q) / q)); self.y = q / (1 - q)
        rel = self.wg.rel
        self.u = np.array([(wtab[dr, (i - R) % L, (j - R) % L] - 1.0) / 0.02 for dr, i, j in rel])
        nm = L + 2 * Rm; d = R - Rm
        self.dw = DualWindowN(nm)
        # map each relative edge to a marginal-window edge (inner or merged cut) or -1
        midx = np.full(len(rel), -1, np.int64); mult = np.zeros(len(rel), np.int64)
        band = np.zeros(len(rel), bool)
        bdist = lambda x, y: max(max(R - x, x - (R + L - 1), 0), max(R - y, y - (R + L - 1), 0))
        for k, (dr, i, j) in enumerate(rel):
            a = (i, j); b = (i + 1, j) if dr == 0 else (i, j + 1)
            band[k] = max(bdist(*a), bdist(*b)) <= mband
            am = (a[0] - d, a[1] - d); bm = (b[0] - d, b[1] - d)
            ia = 0 <= am[0] < nm and 0 <= am[1] < nm; ib = 0 <= bm[0] < nm and 0 <= bm[1] < nm
            if ia and ib:
                midx[k] = self.dw.pedge[(self.dw.vid(*am), self.dw.vid(*bm))]
            elif ia or ib:
                w = am if ia else bm
                midx[k] = self.dw.pedge[(self.dw.vid(*w), -1)]
                mult[k] = 2 if self.dw.corner[midx[k]] else 1
        self.midx, self.mult, self.band = midx, mult, band

    def decode(self, wsyn, Ewin):
        """wsyn: (Wd, Wd) window syndrome; Ewin: errors on the relative edges (reference chain for the marginals)."""
        dw = self.dw
        c0 = np.zeros(dw.m, bool)
        sel = self.midx >= 0
        np.logical_xor.at(c0, self.midx[sel], Ewin[sel].astype(bool))
        ks = np.arange(dw.m)
        P, im = dw.marginals(self.q, c0, ks)                     # P(e in X | D) per marginal-window edge
        w = np.full(len(self.midx), self.wq)
        use = self.band & sel
        p = P[self.midx[use]]
        p = np.where(self.mult[use] == 2, 0.5 * p + (1 - p) * self.y ** 2 / (1 + self.y ** 2), p)
        p = np.clip(p, 1e-300, 1 - 1e-16)
        w[use] = np.clip(np.log1p(-p) - np.log(p), -CLIP, CLIP)
        w = w + TIE * self.u
        Wd = self.wg.Wd
        pm = pymatching.Matching()
        nin = Wd * Wd; nout = 0; bn = []
        for k, (dr, i, j) in enumerate(self.wg.rel):
            a = (i, j); b = (i + 1, j) if dr == 0 else (i, j + 1)
            ina = 0 <= a[0] < Wd and 0 <= a[1] < Wd; inb = 0 <= b[0] < Wd and 0 <= b[1] < Wd
            if ina and inb:
                pm.add_edge(a[0] * Wd + a[1], b[0] * Wd + b[1], weight=float(w[k]), fault_ids={k})
            else:
                ins = a if ina else b
                o = nin + nout; nout += 1; bn.append(o)
                pm.add_edge(ins[0] * Wd + ins[1], o, weight=float(w[k]), fault_ids={k})
        pm.set_boundary_nodes(set(bn))
        s = np.zeros(nin + nout, np.uint8); s[:nin] = wsyn.reshape(-1)
        c = pm.decode(s)
        out = np.zeros(len(self.midx), np.uint8); out[:len(c)] = c
        return out, im


def stage1_pw(patch, pw, H, V):
    L, R = patch.L, patch.R
    D = patch.syndrome(H, V)
    C0H = np.zeros_like(H); C0V = np.zeros_like(V)
    rel = pw.wg.rel; Wd = pw.wg.Wd
    outs = {}
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            X = patch.x0 + a * L; Y = patch.x0 + b * L
            ox, oy = X - R, Y - R
            wsyn = D[ox:ox + Wd, oy:oy + Wd]
            dr, i, j = rel[:, 0], rel[:, 1], rel[:, 2]
            gx, gy = ox + i, oy + j
            Ewin = np.where(dr == 0, H[np.clip(gx + 1, 0, H.shape[0] - 1), np.clip(gy + 1, 0, H.shape[1] - 1)],
                            V[np.clip(gx + 1, 0, V.shape[0] - 1), np.clip(gy + 1, 0, V.shape[1] - 1)])
            corr, im = pw.decode(wsyn, Ewin)
            k = np.nonzero(corr)[0]
            own = (gx[k] >= X) & (gx[k] < X + L) & (gy[k] >= Y) & (gy[k] < Y + L)
            hk = k[own & (dr[k] == 0)]; vk = k[own & (dr[k] == 1)]
            C0H[gx[hk] + 1, gy[hk] + 1] ^= 1
            C0V[gx[vk] + 1, gy[vk] + 1] ^= 1
            outs[(a, b)] = sorted(zip(gx[k].tolist(), gy[k].tolist(), dr[k].tolist()))
    return C0H, C0V, D, outs


if __name__ == "__main__":
    q, L, R, Rm, mb, n, seed = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7])
    wtab = ccwin.weight_table(L, 0.02, 12345)
    cp_ = ccwin.Patch(L, R)
    pw = PWWindow(L, R, Rm, mb, q, wtab)
    P = S3p(L, R, Rm, mb, q)
    rng1 = np.random.default_rng(seed); rng2 = np.random.default_rng(seed)
    mism_ev = mism_out = 0; nb = 0
    for s in range(n):
        H, V = cp_.sample(rng1, q)
        C0H, C0V, D, outs = stage1_pw(cp_, pw, H, V)
        a = ccwin.bad_events(cp_, H, V, C0H, C0V, D)
        E = P.sample_errors(rng2, q)
        Dp = P.syndrome(E)
        C, im = P.committed_pw(E, Dp)
        b = P.events(E, C)
        if (a["flag"], a["long"], a["nres"], a["reach"]) != (b["flag"], b["long"], b["nres"], b["reach"]):
            mism_ev += 1
        # committed sets of the 9 windows, in ccwin global coords (patch coords shifted by x_lo + 1 offset)
        for (da, db), lst in outs.items():
            fid = P.last_outs[(P.cx + da, P.cy + db)]
            other = sorted(zip((P.ex[fid] - P.x_lo - 1).tolist(), (P.ey[fid] - P.y_lo - 1).tolist(), P.ed[fid].tolist()))
            if other != lst:
                mism_out += 1
        nb += a["flag"] or a["long"]
    print(f"V3 S3' q={q} L={L} R={R} Rm={Rm} mband={mb} n={n}: event mismatches {mism_ev}, window-output mismatches "
          f"{mism_out} (of {9 * n}), bad {nb}")
