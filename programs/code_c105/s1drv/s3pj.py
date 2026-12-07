"""REDACTED_NAME, REDACTED_NAME S1 phase 2a: the side-frame driver S3pJ for REDACTED_NAME's identity gate (KILLTEST_S1_v2 REDACTED_SHA).
One noise draw on a side frame serves several targets.  The windows of the union of the open targets' N_1 are decoded
once, through post3's committed_pw as installed (r2thr's K-thread version once r2thr.install has run), and each target's
events are read from that same C_0 with the target's own (cx, cy, N_1), as in its single-type PatchR frame.
Geometry (wdcore_r.PatchR at K = 2, ncols = 2(K + 2) + 2 = 10):
  L frame:    xmin 0, targets L0, L1, L2 at block columns 0, 1, 2 and bulk at 3;
  R frame:    xmax 10L, targets R0, R1, R2 at columns 9, 8, 7 and bulk at 6;
  bulk frame: no code boundary, bulk at 3.
Rows: cy = 1 + K.  Box (REDACTED_NAME's spec, the same for every subset of targets): L x [0, 5L + R + 1), R x [5L - R - 1, 10L),
bulk x [2L - R - 1, 5L + R + 1); y [2L - R - 1, 5L + R + 1).  Edges in PatchR's layout: h edges then v edges, meshgrid 'ij'
over absolute x, y, ravelled x-major.  Windows, weights (absolute coordinates mod L) and stage-1 specs are built by the
pinned tree's own wdcore / post3 code, so each window equals the single-type frame's window of the same block.
The caller has activated code_r2 and installed r2thr; the constructor builds like cert_driver.patch (window pm None,
_pm_cache cleared, r2mem.prepare).  decode(E) returns, per target, flag, long, nres, reach (post3's events), C0 (the
committed C_0 of every decoded window, owned edges only, uint8 over the box) and cx, cy."""
import math
import numpy as np
import wdcore
import r2mem
from post3r import S3pR


class S3pJ(S3pR):
    def __init__(self, L, R, Rm, mband, q, frame, targets):
        K = math.ceil((R + 1) / L)
        assert K == 2 and Rm <= R, "side frames are defined for PatchR's K = 2 (L <= R <= 2L - 1)"
        ncols = 2 * (K + 2) + 2
        pos = {"L": {"L0": 0, "L1": 1, "L2": 2, "bulk": 1 + K},
               "R": {"R0": ncols - 1, "R1": ncols - 2, "R2": ncols - 3, "bulk": ncols - 4},
               "bulk": {"bulk": 1 + K}}[frame]
        targets = list(targets)
        assert targets and len(set(targets)) == len(targets) and all(t in pos for t in targets), (frame, targets)
        xmin, xmax = {"L": (0, None), "R": (None, ncols * L), "bulk": (None, None)}[frame]
        cy = 1 + K
        brows = [cy - 1, cy, cy + 1]

        def n1_of(cx):                                    # PatchR's N_1 of a target at column cx
            bcols = [a for a in (cx - 1, cx, cx + 1) if (xmin is None or a >= 0) and (xmax is None or a * L < xmax)]
            return [(a, b) for a in bcols for b in brows]

        self.targets = {t: dict(cx=pos[t], n1=n1_of(pos[t])) for t in targets}
        union = sorted({ab for t in targets for ab in self.targets[t]["n1"]})
        # wdcore_r.PatchR's attributes, on the side frame's box
        self.L, self.R, self.btype, self.K = L, R, "frame-" + frame, K
        self.wtab = wdcore.weight_table(L, 0.02, 12345)
        self.cx, self.cy = None, cy
        self.n1 = union
        x_lo, x_hi = {"L": (0, 5 * L + R + 1), "R": (5 * L - R - 1, ncols * L), "bulk": (2 * L - R - 1, 5 * L + R + 1)}[frame]
        y_lo, y_hi = 2 * L - R - 1, 5 * L + R + 1
        assert x_lo >= 0 and y_lo >= 0
        for (a, b) in union:                              # every decoded window lies inside the box
            assert max(a * L - R, xmin if xmin is not None else -1) >= x_lo
            assert min((a + 1) * L + R, xmax if xmax is not None else 1 << 60) <= x_hi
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
        for (a, b) in union:
            self.windows[(a, b)] = self._window(a, b)
        self.eblk_a = np.floor_divide(self.ex, L)
        self.eblk_b = np.floor_divide(self.ey, L)
        # post3r.S3pR's stage-1 setup, on the union of the targets' N_1
        self.q, self.Rm, self.mband = q, Rm, mband
        self.y = q / (1 - q)
        self.wq = float(np.log((1 - q) / q))
        self.u = (self.w - 1.0) / 0.02
        self.kwcache = {}
        self.spec = {}
        for (a, b) in union:
            self.spec[(a, b)] = self._spec(a, b)
        # cert_driver.patch
        for w in self.windows.values():
            w["pm"] = None
        self._pm_cache.clear()
        r2mem.prepare(self)

    def decode(self, E):
        E = np.asarray(E, np.uint8)
        assert E.shape == (self.m,)
        D = self.syndrome(E)
        C0, _ = self.committed_pw(E, D)
        out, n1u = {}, self.n1
        try:
            for t, g in self.targets.items():
                self.cx, self.n1 = g["cx"], g["n1"]
                ev = self.events(E, C0)
                out[t] = dict(flag=bool(ev["flag"]), long=bool(ev["long"]), nres=int(ev["nres"]), reach=int(ev["reach"]),
                              C0=C0, cx=g["cx"], cy=self.cy)
        finally:
            self.cx, self.n1 = None, n1u
        return out
