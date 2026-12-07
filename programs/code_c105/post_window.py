"""Exact posterior edge marginals of a box window at the Nishimori point (uniform rate q, free cut boundary), by the
dual Kac-Ward matrix: for a primal edge e with dual bond coupling K_e = -(1/2) ln y'_e (y'_e = y^(1 - 2[e in c0])),
    <sigma_l sigma_r> = t_e + (1 - t_e^2) d ln S/d t_e,   d ln S/d t_e = (1/2) tr(A^-1 dA/dt_e)
(two columns of A^-1 per edge, at the successor rows only), and P(e in c | D) = P([e in c0] xor [sigma_l != sigma_r]).
Decisions only need sign(P - 1/2), i.e. O(1) relative accuracy of O(1) quantities.
DualWindowN: hpair_df.DualWindow generalised to any side n (window = n x n vertices, cut edges merged per vertex)."""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


class DualWindowN:
    def __init__(self, n):
        self.n = n
        vid = lambda x, y: x * n + y
        self.vid = vid
        sq = lambda x, y: x * (n - 1) + y
        nsq = (n - 1) ** 2
        per = []
        for x in range(n - 1):
            per.append(((x, 0), (x + 1, 0)))
        for y in range(n - 1):
            per.append(((n - 1, y), (n - 1, y + 1)))
        for x in range(n - 1, 0, -1):
            per.append(((x, n - 1), (x - 1, n - 1)))
        for y in range(n - 1, 0, -1):
            per.append(((0, y), (0, y - 1)))
        npe = len(per)
        tri = {}
        coords = [(x + .5, y + .5) for x in range(n - 1) for y in range(n - 1)]
        for i, (p, q_) in enumerate(per):
            mx, my = (p[0] + q_[0]) / 2, (p[1] + q_[1]) / 2
            if p[1] == 0 and q_[1] == 0:
                ox, oy = 0, -.5
            elif p[0] == n - 1 and q_[0] == n - 1:
                ox, oy = .5, 0
            elif p[1] == n - 1 and q_[1] == n - 1:
                ox, oy = 0, .5
            else:
                ox, oy = -.5, 0
            tri[frozenset((p, q_))] = nsq + i
            coords.append((mx + ox, my + oy))
        self.coords = np.array(coords)
        pe, dual = [], []
        self.pedge = {}

        def faces(p, q_):
            (x0, y0), (x1, y1) = p, q_
            if y0 == y1:
                x = min(x0, x1)
                return (sq(x, y0 - 1) if y0 >= 1 else tri[frozenset((p, q_))],
                        sq(x, y0) if y0 <= n - 2 else tri[frozenset((p, q_))])
            y = min(y0, y1)
            return (sq(x0 - 1, y) if x0 >= 1 else tri[frozenset((p, q_))],
                    sq(x0, y) if x0 <= n - 2 else tri[frozenset((p, q_))])

        for x in range(n):
            for y in range(n):
                if x + 1 < n:
                    self.pedge[(vid(x, y), vid(x + 1, y))] = len(pe); pe.append((vid(x, y), vid(x + 1, y)))
                    dual.append(faces((x, y), (x + 1, y)))
                if y + 1 < n:
                    self.pedge[(vid(x, y), vid(x, y + 1))] = len(pe); pe.append((vid(x, y), vid(x, y + 1)))
                    dual.append(faces((x, y), (x, y + 1)))
        self.n_int = len(pe)
        corner = []
        for i, (p, q_) in enumerate(per):
            self.pedge[(vid(*p), -1)] = len(pe); pe.append((vid(*p), -1))
            dual.append((nsq + (i - 1) % npe, nsq + i))
            corner.append(p in ((0, 0), (n - 1, 0), (n - 1, n - 1), (0, n - 1)))
        self.corner = np.array([False] * self.n_int + corner)
        self.pe = pe
        self.m = len(pe)
        dual = np.array(dual, np.int64)
        tail = np.empty(2 * self.m, np.int64); head = np.empty(2 * self.m, np.int64)
        tail[0::2] = dual[:, 0]; head[0::2] = dual[:, 1]; tail[1::2] = dual[:, 1]; head[1::2] = dual[:, 0]
        ang = np.arctan2(*(self.coords[head] - self.coords[tail])[:, ::-1].T)
        order = np.argsort(tail, kind="stable")
        starts = np.searchsorted(tail[order], np.arange(len(self.coords) + 1))
        rows, cols, ph = [], [], []
        for e in range(2 * self.m):
            for e2 in order[starts[head[e]]:starts[head[e] + 1]]:
                if e2 == (e ^ 1):
                    continue
                th = (ang[e2] - ang[e] + np.pi) % (2 * np.pi) - np.pi
                rows.append(e); cols.append(e2); ph.append(np.exp(0.5j * th))
        self.rows = np.array(rows, np.int64); self.cols = np.array(cols, np.int64); self.ph = np.array(ph)
        # successors per directed edge (CSR over rows)
        o = np.argsort(self.rows, kind="stable")
        self.rows_s, self.cols_s, self.ph_s = self.rows[o], self.cols[o], self.ph[o]
        self.rstart = np.searchsorted(self.rows_s, np.arange(2 * self.m + 1))

    def weights(self, q, c0):
        t = np.where(self.corner, (1 - 2 * q) ** 2, 1 - 2 * q)
        return np.where(c0, -t, t)

    def factor(self, te):
        vals = np.repeat(te, 2)[self.rows] * self.ph
        N = 2 * self.m
        A = (sp.identity(N, dtype=np.complex128, format="csc") - sp.csc_matrix((vals, (self.rows, self.cols)), shape=(N, N))).tocsc()
        return A, spla.splu(A, permc_spec="MMD_AT_PLUS_A", diag_pivot_thresh=0.01)

    def marginals(self, q, c0, ks, batch=256):
        """P(e in c | D) for primal edges ks (window-local indices), D = boundary of c0 in the window."""
        te = self.weights(q, c0)
        A, lu = self.factor(te)
        N = 2 * self.m
        ks = np.asarray(ks)
        g = np.zeros(len(ks), np.complex128)
        for s0 in range(0, len(ks), batch):
            kb = ks[s0:s0 + batch]
            dirs = np.concatenate([2 * kb, 2 * kb + 1])
            B = np.zeros((N, len(dirs)), np.complex128)
            B[dirs, np.arange(len(dirs))] = 1.0
            X = lu.solve(B)
            acc = np.zeros(len(dirs), np.complex128)
            for j, d in enumerate(dirs):
                a, b = self.rstart[d], self.rstart[d + 1]
                acc[j] = -np.sum(X[self.cols_s[a:b], j] * self.ph_s[a:b])
            g[s0:s0 + len(kb)] = 0.5 * (acc[: len(kb)] + acc[len(kb):])
        t = te[ks]
        corr = t + (1 - t * t) * g.real                  # <sigma_l sigma_r>
        p_unsat = 0.5 * (1 - corr)
        P = np.where(c0[ks], 1 - p_unsat, p_unsat)
        return P, float(np.max(np.abs(g.imag)) if len(g) else 0.0)
