"""developer 2: windowed stage-1 decoder (developer 1's S3 stage 1, 3D) on the phenomenological decoding graph, and the
bad-block events.

Graph (one error sector of the planar code, repeated rounds, uniform data and measurement flip rate p):
  vertices (t, X, Y), 0 <= t < nT*L (detector layers; the time sides are smooth: no edges leave them),
  0 <= X < nX*L (left/right sides smooth), Y unbounded here (every certified block is >= 2 rows from the rough
  sides, and its events never see them, since R < L);
  edges: unit steps along t, X, Y; each flips independently with probability p.
Arrays are indexed [t, X, Y].  Ex[t,X,Y] = edge (t,X,Y)-(t,X+1,Y); Ey: (t,X,Y)-(t,X,Y+1); Et: (t,X,Y)-(t+1,X,Y).
An edge is stored at, and owned by the block of, its lower endpoint (its base).

Blocks: [bt L, bt L + L) x [bx L, bx L + L) x [by L, by L + L).
Window of a block: vertices within l_inf distance R of it, clipped to the code.  Window graph: edges with both
ends in the window, plus one boundary edge for each window vertex that has an edge to a code vertex outside the
window (cut edges; at most one boundary edge per vertex, all weights 1, so no parallel edges).  Uniform weights.
Stage 1: PyMatching 2.4.0 (merge_strategy "disallow", never "smallest-weight") on the canonical window graph
(nodes in C order of (t, X, Y) relative to the window corner); keep the edges owned by the block.
bad(c) = flagged(c) or long(c):
  flagged(c): D' = D xor boundary(C0) has a vertex in c;
  long(c): some path of F = E xor C0 with all edges inside N_1(c) (clipped to the code) joins a vertex of c to a
           vertex at l_inf distance L from c.
"""
from __future__ import annotations

import numpy as np
import pymatching
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components


def window_matching(shape, cut_lo, cut_hi):
    """Matching for a box window of shape (St, SX, SY).  cut_lo[a] / cut_hi[a]: True if the window's low / high
    face along axis a has code vertices beyond it (then every vertex on that face gets one boundary edge)."""
    St, SX, SY = shape
    n = St * SX * SY
    idx = np.arange(n, dtype=np.int64).reshape(shape)
    rows, cols = [], []
    ne = 0
    for a in range(3):
        sl_lo = [slice(None)] * 3
        sl_hi = [slice(None)] * 3
        sl_lo[a] = slice(0, shape[a] - 1)
        sl_hi[a] = slice(1, shape[a])
        u = idx[tuple(sl_lo)].ravel()
        v = idx[tuple(sl_hi)].ravel()
        k = len(u)
        e = np.arange(ne, ne + k, dtype=np.int64)
        rows += [u, v]
        cols += [e, e]
        ne += k
    bmask = np.zeros(shape, bool)
    for a in range(3):
        if cut_lo[a]:
            sl = [slice(None)] * 3
            sl[a] = 0
            bmask[tuple(sl)] = True
        if cut_hi[a]:
            sl = [slice(None)] * 3
            sl[a] = shape[a] - 1
            bmask[tuple(sl)] = True
    bv = idx[bmask].ravel()
    eb = np.arange(ne, ne + len(bv), dtype=np.int64)
    rows.append(bv)
    cols.append(eb)
    ne += len(bv)
    r = np.concatenate(rows)
    c = np.concatenate(cols)
    H = sp.csc_matrix((np.ones(len(r), np.uint8), (r, c)), shape=(n, ne))
    return pymatching.Matching.from_check_matrix(H, weights=np.ones(ne), merge_strategy="disallow")


class Patch:
    """Simulation patch for a set of target blocks (all in block row by = 0) of a code with nX x nT blocks in (X, t).
    targets: list of (bt, bx).  Holds the window matchings per translation class."""

    def __init__(self, L, R, nX, nT, targets, p, lazy=False):
        """lazy=True: do not build the window matchings (the class-major engine builds them one class at a time);
        self.classes maps each class key to (window shape, cut_lo, cut_hi, list of its windows)."""
        assert 1 <= R < L
        self.L, self.R, self.nX, self.nT, self.p = L, R, nX, nT, p
        self.targets = list(targets)
        WT, WX = nT * L, nX * L
        self.code = (WT, WX)
        bts = sorted({bt for bt, bx in targets})
        bxs = sorted({bx for bt, bx in targets})
        need_t = range(max(0, bts[0] - 1), min(nT, bts[-1] + 2))
        need_x = range(max(0, bxs[0] - 1), min(nX, bxs[-1] + 2))
        self.blocks = [(bt, bx, by) for bt in need_t for bx in need_x for by in (-1, 0, 1)]
        # absolute vertex ranges [lo, hi) of the patch: windows of needed blocks + 1, clipped (t, X); Y unclipped
        t_lo = max(0, need_t[0] * L - R - 1)
        t_hi = min(WT, need_t[-1] * L + L + R + 1)
        x_lo = max(0, need_x[0] * L - R - 1)
        x_hi = min(WX, need_x[-1] * L + L + R + 1)
        y_lo = -L - R - 1
        y_hi = 2 * L + R + 1
        self.org = np.array([t_lo, x_lo, y_lo])
        self.shape = (t_hi - t_lo, x_hi - x_lo, y_hi - y_lo)
        self.mcache = {}
        self.classes = {}
        self.wins = []                 # per needed block: window slices, class key, window corner, block corner
        for (bt, bx, by) in self.blocks:
            b0 = np.array([bt * L, bx * L, by * L])
            lo = b0 - R
            hi = b0 + L + R
            cut_lo, cut_hi = [], []
            for a, W in enumerate((WT, WX, None)):
                if W is not None:
                    cut_lo.append(bool(lo[a] > 0))
                    cut_hi.append(bool(hi[a] < W))
                    lo[a] = max(lo[a], 0)
                    hi[a] = min(hi[a], W)
                else:
                    cut_lo.append(True)
                    cut_hi.append(True)
            key = (tuple(int(z) for z in lo - b0), tuple(int(z) for z in hi - b0), tuple(cut_lo), tuple(cut_hi))
            wshape = tuple(int(z) for z in hi - lo)
            if not lazy and key not in self.mcache:
                self.mcache[key] = window_matching(wshape, cut_lo, cut_hi)
            pl = lo - self.org
            ph = hi - self.org
            sl = tuple(slice(int(pl[a]), int(ph[a])) for a in range(3))
            w = dict(sl=sl, key=key, shape=wshape, wlo=pl, blo=b0 - self.org)
            self.wins.append(w)
            self.classes.setdefault(key, (wshape, list(cut_lo), list(cut_hi), []))[3].append(w)
        self.nodes_decoded = sum(int(np.prod(w["shape"])) for w in self.wins)

    # ------------------------------------------------------------------ sampling
    def sample(self, rng):
        St, SX, SY = self.shape
        p = self.p
        Ex = rng.random((St, SX - 1, SY)) < p
        Ey = rng.random((St, SX, SY - 1)) < p
        Et = rng.random((St - 1, SX, SY)) < p
        return Ex, Ey, Et

    @staticmethod
    def boundary(Ex, Ey, Et, shape):
        D = np.zeros(shape, np.uint8)
        Ex8, Ey8, Et8 = Ex.view(np.uint8), Ey.view(np.uint8), Et.view(np.uint8)
        D[:, :-1, :] ^= Ex8
        D[:, 1:, :] ^= Ex8
        D[:, :, :-1] ^= Ey8
        D[:, :, 1:] ^= Ey8
        D[:-1, :, :] ^= Et8
        D[1:, :, :] ^= Et8
        return D

    # ------------------------------------------------------------------ stage 1
    def new_c0(self):
        St, SX, SY = self.shape
        return (np.zeros((St, SX - 1, SY), bool), np.zeros((St, SX, SY - 1), bool), np.zeros((St - 1, SX, SY), bool))

    def commit(self, m, D, w, C0):
        """decode window w (matching m) on syndrome D and set the edges owned by w's block in C0 = (Cx, Cy, Ct)."""
        Cx, Cy, Ct = C0
        L = self.L
        syn = D[w["sl"]].ravel()
        ed = m.decode_to_edges_array(syn)
        ed = ed[(ed[:, 0] >= 0) & (ed[:, 1] >= 0)]
        if len(ed) == 0:
            return
        a = np.minimum(ed[:, 0], ed[:, 1])
        b = np.maximum(ed[:, 0], ed[:, 1])
        sh = w["shape"]
        ta, xa, ya = np.unravel_index(a, sh)
        tb, xb, yb = np.unravel_index(b, sh)
        pa_t = ta + w["wlo"][0]
        pa_x = xa + w["wlo"][1]
        pa_y = ya + w["wlo"][2]
        bt0, bx0, by0 = w["blo"]
        own = ((pa_t >= bt0) & (pa_t < bt0 + L) & (pa_x >= bx0) & (pa_x < bx0 + L) & (pa_y >= by0) &
               (pa_y < by0 + L))
        dt = (tb - ta)[own]
        dx = (xb - xa)[own]
        pt, px, py = pa_t[own], pa_x[own], pa_y[own]
        mt = dt == 1
        mx = dx == 1
        my = ~(mt | mx)
        Ct[pt[mt], px[mt], py[mt]] = True
        Cx[pt[mx], px[mx], py[mx]] = True
        Cy[pt[my], px[my], py[my]] = True

    def stage1(self, D):
        """C0 as three boolean arrays (same shapes as Ex, Ey, Et); block-major order, cached matchings."""
        C0 = self.new_c0()
        for w in self.wins:
            self.commit(self.mcache[w["key"]], D, w, C0)
        return C0

    def stage1_batch(self, Ds):
        """class-major order over a batch of syndromes: one window class's matching alive at a time."""
        C0s = [self.new_c0() for _ in Ds]
        for key in sorted(self.classes):
            wshape, cut_lo, cut_hi, wl = self.classes[key]
            m = self.mcache[key] if key in self.mcache else window_matching(wshape, cut_lo, cut_hi)
            for D, C0 in zip(Ds, C0s):
                for w in wl:
                    self.commit(m, D, w, C0)
            del m
        return C0s

    # ------------------------------------------------------------------ events
    @staticmethod
    def _fedges(Fx, Fy, Ft, lo, hi, shape_full=None):
        """F edges with both endpoints in the box [lo, hi) (patch coordinates): local endpoint coordinates."""
        us, vs = [], []
        for F, a in ((Ft, 0), (Fx, 1), (Fy, 2)):
            sl = [slice(int(lo[b]), int(hi[b])) for b in range(3)]
            sl[a] = slice(int(lo[a]), int(hi[a] - 1))
            nz = np.nonzero(F[tuple(sl)])
            u = np.stack(nz, 1)
            v = u.copy()
            v[:, a] += 1
            us.append(u)
            vs.append(v)
        return np.concatenate(us), np.concatenate(vs)

    @staticmethod
    def _components(u, v, ss):
        """labels of the vertices appearing in the edge list (local coords u, v in box of shape ss)."""
        fu = (u[:, 0] * ss[1] + u[:, 1]) * ss[2] + u[:, 2]
        fv = (v[:, 0] * ss[1] + v[:, 1]) * ss[2] + v[:, 2]
        verts, inv = np.unique(np.concatenate([fu, fv]), return_inverse=True)
        m = len(fu)
        nv = len(verts)
        G = sp.coo_matrix((np.ones(m, np.int8), (inv[:m], inv[m:])), shape=(nv, nv)).tocsr()
        nc, lab = connected_components(G, directed=False)
        t = verts // (ss[1] * ss[2])
        x = (verts // ss[2]) % ss[1]
        y = verts % ss[2]
        return np.stack([t, x, y], 1), lab, nc

    def events(self, Ex, Ey, Et, D, Cx, Cy, Ct):
        """per target (bt, bx): (flagged, long)."""
        L = self.L
        shape = self.shape
        Dp = D ^ self.boundary(Cx, Cy, Ct, shape)
        Fx, Fy, Ft = Ex ^ Cx, Ey ^ Cy, Et ^ Ct
        u, v = self._fedges(Fx, Fy, Ft, (0, 0, 0), shape)
        out = {}
        if len(u):
            P, lab, nc = self._components(u, v, shape)
            bmin = np.full((nc, 3), 1 << 30, np.int64)
            bmax = np.full((nc, 3), -(1 << 30), np.int64)
            for a in range(3):
                np.minimum.at(bmin[:, a], lab, P[:, a])
                np.maximum.at(bmax[:, a], lab, P[:, a])
        for (bt, bx) in self.targets:
            b0 = np.array([bt * L, bx * L, 0]) - self.org
            sl = tuple(slice(int(b0[a]), int(b0[a] + L)) for a in range(3))
            flagged = bool(Dp[sl].any())
            lng = False
            if len(u):
                inc = np.all((P >= b0) & (P < b0 + L), axis=1)
                labs = np.unique(lab[inc])
                if len(labs):
                    reach = np.any((bmin[labs] <= b0 - L) | (bmax[labs] >= b0 + 2 * L - 1), axis=1)
                    if reach.any():
                        lng = self._long_exact(Fx, Fy, Ft, b0, (bt, bx))
            out[(bt, bx)] = (flagged, lng)
        return out

    def _long_exact(self, Fx, Fy, Ft, b0, btx):
        L = self.L
        WT, WX = self.code
        bt, bx = btx
        cabs = np.array([bt * L, bx * L, 0])
        lo_abs = np.array([max(0, (bt - 1) * L), max(0, (bx - 1) * L), -L])
        hi_abs = np.array([min(WT, (bt + 2) * L), min(WX, (bx + 2) * L), 2 * L])
        lo = lo_abs - self.org
        hi = hi_abs - self.org
        ss = tuple(int(hi[a] - lo[a]) for a in range(3))
        u, v = self._fedges(Fx, Fy, Ft, lo, hi)
        if len(u) == 0:
            return False
        u = u - 0
        v = v - 0
        P, lab, nc = self._components(u, v, ss)       # local coords relative to lo
        Pa = P + lo_abs                                # absolute coords
        inc = np.all((Pa >= cabs) & (Pa < cabs + L), axis=1)
        dist = np.max(np.maximum(cabs - Pa, Pa - (cabs + L - 1)), axis=1)
        far = dist >= L
        t = np.zeros(nc, bool)
        t[lab[inc]] = True
        return bool(t[lab[far]].any())

    def run_one(self, rng):
        Ex, Ey, Et = self.sample(rng)
        D = self.boundary(Ex, Ey, Et, self.shape)
        Cx, Cy, Ct = self.stage1(D)
        return self.events(Ex, Ey, Et, D, Cx, Cy, Ct)
