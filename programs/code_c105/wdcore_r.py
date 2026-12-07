"""Generic-R block patch for S3' (window radius R may exceed L), generalising REDACTED_NAME's wdcore.Patch (which assumes
R < L) without changing it.  Conventions identical to wdcore: vertices (x, y); edges h(x,y), v(x,y); block (a,b) =
[aL, aL+L) x [bL, bL+L); an edge is owned by the block of its left/lower endpoint; S3 weights 1 + 0.02 u (u-table,
wseed 12345); canonical window graphs (wdcore.Patch._window, unchanged: vertices within l_inf R of the block clipped to
the code, edges with >= 1 endpoint in the window in canonical order, cut edges to boundary nodes).
Block types for a smooth code boundary at x = 0 (L-types) or x = W - 1 (R-types): with K = ceil((R + 1)/L) block
columns of window reach, the target block lies in block column k = 0..K of its side (types L0..LK, R0..RK) or is bulk
(windows of all of N_1(c) unclipped).  K = 1 for R < L (the 5 types of S3); K = 2 for L <= R < 2L (7 types: L0-L2,
R0-R2, bulk).  Rows are open (the rough boundary is handled by the convention that the K + 1 block rows next to each
rough side are bad).  The target block sits at block row cy = 1 + K (and bulk block column cx = 1 + K), so that patch
coordinates are non-negative; for R < L this is (2, 2) as in wdcore, and the patch box, edge order and error stream
coincide with wdcore.Patch exactly."""
import math
import numpy as np
import wdcore


class PatchR(wdcore.Patch):
    def __init__(self, L, R, btype, eta=0.02, wseed=12345, ncols=None):
        K = math.ceil((R + 1) / L)
        types = ["bulk"] + [f"{s}{k}" for s in "LR" for k in range(K + 1)]
        assert btype in types, f"btype {btype} not in {types} for L={L}, R={R}"
        if ncols is None:
            ncols = 8 if K == 1 else 2 * (K + 2) + 2
        self.L, self.R, self.btype, self.K = L, R, btype, K
        self.wtab = wdcore.weight_table(L, eta, wseed)
        cy = 1 + K
        if btype == "bulk":
            cx, xmin, xmax = 1 + K, None, None
        elif btype[0] == "L":
            cx, xmin, xmax = int(btype[1:]), 0, None
        else:
            cx = ncols - 1 - int(btype[1:])
            xmin, xmax = None, ncols * L
        self.cx, self.cy = cx, cy
        bcols = [a for a in (cx - 1, cx, cx + 1) if (xmin is None or a >= 0) and (xmax is None or a * L < xmax)]
        brows = [cy - 1, cy, cy + 1]
        self.n1 = [(a, b) for a in bcols for b in brows]
        x_lo = min(bcols) * L - R - 1
        x_hi = (max(bcols) + 1) * L + R + 1
        if xmin is not None:
            x_lo = max(x_lo, xmin)
        if xmax is not None:
            x_hi = min(x_hi, xmax)
        y_lo = min(brows) * L - R - 1
        y_hi = (max(brows) + 1) * L + R + 1
        assert x_lo >= 0 and y_lo >= 0
        self.x_lo, self.x_hi, self.y_lo, self.y_hi = x_lo, x_hi, y_lo, y_hi
        self.xmin, self.xmax = xmin, xmax
        nxp, nyp = x_hi - x_lo, y_hi - y_lo
        self.nxp, self.nyp = nxp, nyp
        hx, hy = np.meshgrid(np.arange(x_lo, x_hi - 1), np.arange(y_lo, y_hi), indexing="ij")
        vx, vy = np.meshgrid(np.arange(x_lo, x_hi), np.arange(y_lo, y_hi - 1), indexing="ij")
        self.ex = np.concatenate([hx.ravel(), vx.ravel()])
        self.ey = np.concatenate([hy.ravel(), vy.ravel()])
        self.ed = np.concatenate([np.zeros(hx.size, np.int64), np.ones(vx.size, np.int64)])
        self.m = len(self.ex)
        self.nh = hx.size
        self.w = self.wtab[self.ed, self.ex % L, self.ey % L]
        self.hidx = np.arange(self.nh).reshape(nxp - 1, nyp)
        self.vidx = (self.nh + np.arange(vx.size)).reshape(nxp, nyp - 1)
        self.windows = {}
        self._pm_cache = {}
        for (a, b) in self.n1:
            self.windows[(a, b)] = self._window(a, b)
        self.eblk_a = np.floor_divide(self.ex, L)
        self.eblk_b = np.floor_divide(self.ey, L)
