"""Per-sample statistics for REDACTED_NAME's B3c review (C1), computed AFTER the stage-1 decode from quantities the decode
already produced; nothing here changes a window solve or a block event.
For a code_r1 patch P (wdcore_r.PatchR / post3r.S3pR) after P.committed_pw(E, D):
  N_1 region: the vertex box of the 9 blocks around the target (clipped to the code), as in post_s3.PostPatch.events.
  fclust(E, C0): F = E xor C0 on the edges with both ends in the N_1 region (the F of the "long" event); its connected
    components (through shared vertices); for each, the l_inf diameter max(xmax - xmin, ymax - ymin) of its vertices
    and a CENSORED flag if it has a vertex on an outer side of the N_1 region that lies inside the code (an open side;
    a smooth code side is a real boundary, not a censoring).  Returned as two sparse histograms {diameter: count}
    (uncensored, censored), the number of components, and for every component of diameter >= BIG_D its bounding box
    [xmax - xmin, ymax - ymin, censored] (the exact minus-sampling exposure of the tail analysis needs both sides).
  disagree(): every pair of the 9 stage-1 windows, every edge inside the N_1 region that belongs to both window graphs:
    the two window corrections (post3's last_outs, all window edges) agree or not on that edge.  Depth of an edge in a
    window = l_inf distance of its nearer endpoint to the nearest FREE side of the window (a side with cut edges; a
    smooth code side is not free); a cut edge has depth 0.  The pair depth is the smaller of the two window depths.
    Returned as a sparse histogram {pair depth: number of disagreeing (edge, pair) observations}.  The matching
    denominators {pair depth: number of observations} are geometry only (the same for every sample): geometry().
  seam() and fset(E, C0): the per-sample data from which REDACTED_NAME's seam-stitched S3^sigma (B3AB_NOTE 2.3, w <= L/4)
    is computed afterwards without new window solves: the window values on the seam-zone edges where the windows
    disagree, and F on the N_1 region (S3^sigma's composite equals C0 off the disagreement edges)."""
import base64
import zlib
import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components


def pack_ids(ids):
    """sorted edge ids -> base64(zlib(int32 deltas))"""
    a = np.diff(np.asarray(ids, np.int64), prepend=0).astype(np.int32)
    return base64.b64encode(zlib.compress(a.tobytes(), 6)).decode()


def unpack_ids(s):
    return np.cumsum(np.frombuffer(zlib.decompress(base64.b64decode(s)), np.int32).astype(np.int64))


def pack_u16(v):
    return base64.b64encode(zlib.compress(np.asarray(v, np.uint16).tobytes(), 6)).decode()


def unpack_u16(s):
    return np.frombuffer(zlib.decompress(base64.b64decode(s)), np.uint16)


class B1Stats:
    BIG_D = 24

    def __init__(self, P):
        self.P = P
        L, R = P.L, P.R
        bc = sorted({a for a, b in P.n1}); br = sorted({b for a, b in P.n1})
        X0, X1 = bc[0] * L, (bc[-1] + 1) * L
        if P.xmin is not None:
            X0 = max(X0, P.xmin)
        if P.xmax is not None:
            X1 = min(X1, P.xmax)
        Y0, Y1 = br[0] * L, (br[-1] + 1) * L
        self.box = (X0, X1, Y0, Y1)
        ex, ey, ed = P.ex, P.ey, P.ed
        ex2 = np.where(ed == 0, ex + 1, ex); ey2 = np.where(ed == 1, ey + 1, ey)
        self.ex, self.ey, self.ex2, self.ey2 = ex, ey, ex2, ey2
        self.inN1 = (ex >= X0) & (ex2 < X1) & (ey >= Y0) & (ey2 < Y1)
        # open (censoring) sides of the N_1 region
        code_lo = P.xmin if P.xmin is not None else -10**9
        code_hi = P.xmax if P.xmax is not None else 10**9
        self.open_left, self.open_right = X0 > code_lo, X1 < code_hi
        # windows: membership, depth
        self.keys = sorted(P.n1)
        self.inw, self.dep = {}, {}
        BIG = np.int32(1 << 30)
        for (a, b) in self.keys:
            fids = P.spec[(a, b)]["fids"] if hasattr(P, "spec") else P.windows[(a, b)]["fids"]
            inw = np.zeros(P.m, bool); inw[fids] = True
            wx0, wx1 = a * L - R, a * L + L + R
            wy0, wy1 = b * L - R, b * L + L + R
            fl = True; fr = True
            if P.xmin is not None and wx0 <= P.xmin:
                wx0, fl = P.xmin, False
            if P.xmax is not None and wx1 >= P.xmax:
                wx1, fr = P.xmax, False

            def vdep(x, y):
                d = np.minimum(y - wy0, wy1 - 1 - y)
                if fl:
                    d = np.minimum(d, x - wx0)
                if fr:
                    d = np.minimum(d, wx1 - 1 - x)
                inside = (x >= wx0) & (x < wx1) & (y >= wy0) & (y < wy1)
                return np.where(inside, d, -1)
            d1 = vdep(ex, ey); d2 = vdep(ex2, ey2)
            dep = np.where((d1 < 0) | (d2 < 0), 0, np.minimum(d1, d2)).astype(np.int32)
            dep[~inw] = BIG
            self.inw[(a, b)], self.dep[(a, b)] = inw, dep
        self.pairs = [(i, j) for i in range(len(self.keys)) for j in range(i + 1, len(self.keys))]
        self.Rmax = R + 1
        # seam zone (saved for S3^sigma post-processing, REDACTED_NAME B3AB_NOTE 2.3): edges of the N_1 region with an end
        # within L//4 + 1 of an interior block interface (the line x = aL - 1/2 between block columns, rows alike)
        ws = L // 4 + 2
        near = np.zeros(P.m, bool)
        for a in bc[1:]:
            near |= (np.abs(ex - (a * L - 0.5)) <= ws) | (np.abs(ex2 - (a * L - 0.5)) <= ws)
        for b in br[1:]:
            near |= (np.abs(ey - (b * L - 0.5)) <= ws) | (np.abs(ey2 - (b * L - 0.5)) <= ws)
        self.zone = np.nonzero(near & self.inN1)[0]
        self.zone_memb = np.zeros(len(self.zone), np.uint16)
        for i, k in enumerate(self.keys):
            self.zone_memb |= self.inw[k][self.zone].astype(np.uint16) << np.uint16(i)

    def geometry(self):
        """{pair depth: number of (edge, pair) observations inside the N_1 region}, the denominators of disagree()."""
        tot = np.zeros(self.Rmax + 2, np.int64)
        for i, j in self.pairs:
            ki, kj = self.keys[i], self.keys[j]
            msk = self.inw[ki] & self.inw[kj] & self.inN1
            d = np.minimum(self.dep[ki][msk], self.dep[kj][msk])
            tot += np.bincount(np.minimum(d, self.Rmax + 1), minlength=self.Rmax + 2)
        return {int(k): int(v) for k, v in enumerate(tot) if v}

    def disagree(self):
        P = self.P
        M = {}
        for k in self.keys:
            m = np.zeros(P.m, bool); m[P.last_outs[k]] = True
            M[k] = m
        self._M = M
        h = np.zeros(self.Rmax + 2, np.int64)
        for i, j in self.pairs:
            ki, kj = self.keys[i], self.keys[j]
            msk = self.inw[ki] & self.inw[kj] & self.inN1 & (M[ki] != M[kj])
            if msk.any():
                d = np.minimum(self.dep[ki][msk], self.dep[kj][msk])
                h += np.bincount(np.minimum(d, self.Rmax + 1), minlength=self.Rmax + 2)
        return {int(k): int(v) for k, v in enumerate(h) if v}

    def seam(self):
        """after disagree(): the seam-zone edges where the windows containing the edge do not all agree, as (sorted
        edge ids, values) with bit i of a value = window keys[i]'s correction on the edge (0 outside the window)"""
        v = np.zeros(len(self.zone), np.uint16)
        for i, k in enumerate(self.keys):
            v |= self._M[k][self.zone].astype(np.uint16) << np.uint16(i)
        v &= self.zone_memb
        d = (v != 0) & (v != self.zone_memb)
        return self.zone[d], v[d]

    def fset(self, E, C0):
        """F = E xor C0 on the edges of the N_1 region (sorted edge ids): with seam() it is all S3^sigma's events need"""
        return np.nonzero(((E ^ C0).astype(bool)) & self.inN1)[0]

    def fclust(self, E, C0):
        P = self.P
        X0, X1, Y0, Y1 = self.box
        sel = np.nonzero(((E ^ C0).astype(bool)) & self.inN1)[0]
        if len(sel) == 0:
            return {}, {}, 0, []
        ny = P.nyp
        u = (self.ex[sel] - P.x_lo) * ny + (self.ey[sel] - P.y_lo)
        v = (self.ex2[sel] - P.x_lo) * ny + (self.ey2[sel] - P.y_lo)
        verts, inv = np.unique(np.concatenate([u, v]), return_inverse=True)
        nv = len(verts)
        A = sp.coo_matrix((np.ones(len(sel)), (inv[:len(sel)], inv[len(sel):])), shape=(nv, nv))
        nc, lab = connected_components(A, directed=False)
        vx = verts // ny + P.x_lo; vy = verts % ny + P.y_lo
        order = np.argsort(lab, kind="stable")
        lab_s, vx_s, vy_s = lab[order], vx[order], vy[order]
        starts = np.r_[0, np.nonzero(np.diff(lab_s))[0] + 1]
        xmin = np.minimum.reduceat(vx_s, starts); xmax = np.maximum.reduceat(vx_s, starts)
        ymin = np.minimum.reduceat(vy_s, starts); ymax = np.maximum.reduceat(vy_s, starts)
        diam = np.maximum(xmax - xmin, ymax - ymin)
        cen = (ymin == Y0) | (ymax == Y1 - 1)
        if self.open_left:
            cen |= xmin == X0
        if self.open_right:
            cen |= xmax == X1 - 1
        hu = np.bincount(diam[~cen]) if (~cen).any() else np.zeros(0, np.int64)
        hc = np.bincount(diam[cen]) if cen.any() else np.zeros(0, np.int64)
        bb = [[int(xmax[i] - xmin[i]), int(ymax[i] - ymin[i]), int(cen[i])] for i in np.nonzero(diam >= self.BIG_D)[0]]
        return ({int(k): int(c) for k, c in enumerate(hu) if c}, {int(k): int(c) for k, c in enumerate(hc) if c},
                int(nc), bb)
