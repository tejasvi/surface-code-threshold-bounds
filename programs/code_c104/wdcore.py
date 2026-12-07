"""REDACTED_NAME canonical implementation (code capacity): the decoder's window graphs and the block-event sampler used for the
pre-registered certificate.  Block types:
  'bulk'          : target block with open sides (all 9 windows unclipped);
  'L0', 'L1'      : target block in block column 0 / 1, the code's smooth boundary at x = 0;
  'R0', 'R1'      : target block in the last / second-to-last block column, the smooth boundary at x = W - 1.
Rough boundaries (rows 0, 1, n-2, n-1 of blocks) are not sampled: the certificate takes P(bad) <= 1 there.

Conventions (identical to fullcode.py except for the canonical construction below):
  vertices (x, y); edges h(x,y) = (x,y)-(x+1,y) [dir 0], v(x,y) = (x,y)-(x,y+1) [dir 1]; block (a,b) =
  [aL, aL+L) x [bL, bL+L); an edge is owned by the block of its left/lower endpoint; weights
  w = 1 + eta * u[dir, x mod L, y mod L], u ~ U(-1,1) from numpy default_rng(wseed);
  window of block b = code vertices within l_inf distance R of b; window graph: vertices in lexicographic order of
  (x - x0, y - y0) (x0, y0 = window block origin); edges in lexicographic order of (left/lower endpoint, dir) over
  all code edges with >= 1 endpoint in the window; internal edges between window nodes, cut edges to their own
  boundary node (appended in edge order); decoded by PyMatching 2.4.0 (no merge_strategy; no parallel edges exist).
bad(c) = flagged(c) or long(c):
  flagged(c): the residual D' = D xor dC_0 has a vertex in c;
  long(c): an F = E xor C_0 path inside N_1(c) (clipped to the code) from a vertex of c reaches a vertex at l_inf
           distance >= L from c.
"""
import numpy as np
import pymatching


def weight_table(L, eta, wseed):
    rng = np.random.default_rng(wseed)
    return 1.0 + eta * rng.uniform(-1.0, 1.0, size=(2, L, L))


class Patch:
    def __init__(self, L, R, btype, eta=0.02, wseed=12345, ncols=8):
        """ncols: number of block columns of the code in the x direction for L/R types (>= 4); the y direction is
        open.  Target block row is 2 in a patch of rows [0, 5) (rows of blocks), open above and below."""
        assert R < L, "this implementation assumes R < L (windows reach only neighbouring blocks)"
        self.L, self.R, self.btype = L, R, btype
        self.wtab = weight_table(L, eta, wseed)
        cy = 2
        if btype == "bulk":
            cx, xmin, xmax = 2, None, None
        elif btype in ("L0", "L1"):
            cx, xmin, xmax = int(btype[1]), 0, None
        elif btype in ("R0", "R1"):
            cx = ncols - 1 - int(btype[1])
            xmin, xmax = None, ncols * L          # code vertices x < ncols*L
        else:
            raise ValueError(btype)
        self.cx, self.cy = cx, cy
        # block columns/rows of N_1(c) present in the code
        bcols = [a for a in (cx - 1, cx, cx + 1) if (xmin is None or a >= 0) and (xmax is None or a * L < xmax)]
        brows = [cy - 1, cy, cy + 1]
        self.n1 = [(a, b) for a in bcols for b in brows]
        # patch vertex box: windows of N_1 blocks, +1 margin on open sides
        x_lo = min(bcols) * L - R - 1
        x_hi = (max(bcols) + 1) * L + R + 1
        if xmin is not None:
            x_lo = max(x_lo, xmin)
        if xmax is not None:
            x_hi = min(x_hi, xmax)
        y_lo = min(brows) * L - R - 1
        y_hi = (max(brows) + 1) * L + R + 1
        self.x_lo, self.x_hi, self.y_lo, self.y_hi = x_lo, x_hi, y_lo, y_hi
        self.xmin, self.xmax = xmin, xmax
        nxp, nyp = x_hi - x_lo, y_hi - y_lo
        self.nxp, self.nyp = nxp, nyp
        # patch edges: h(x,y) for x, x+1 in the patch; v(x,y) for y, y+1 in the patch
        hx, hy = np.meshgrid(np.arange(x_lo, x_hi - 1), np.arange(y_lo, y_hi), indexing="ij")
        vx, vy = np.meshgrid(np.arange(x_lo, x_hi), np.arange(y_lo, y_hi - 1), indexing="ij")
        self.ex = np.concatenate([hx.ravel(), vx.ravel()])
        self.ey = np.concatenate([hy.ravel(), vy.ravel()])
        self.ed = np.concatenate([np.zeros(hx.size, np.int64), np.ones(vx.size, np.int64)])
        self.m = len(self.ex)
        self.nh = hx.size
        self.w = self.wtab[self.ed, self.ex % L, self.ey % L]
        # edge index lookup
        self.hidx = np.arange(self.nh).reshape(nxp - 1, nyp)
        self.vidx = (self.nh + np.arange(vx.size)).reshape(nxp, nyp - 1)
        self.windows = {}
        self._pm_cache = {}                       # identical relative window graphs share one Matching object
        for (a, b) in self.n1:
            self.windows[(a, b)] = self._window(a, b)
        # ownership of edges by N_1 blocks
        self.eblk_a = np.floor_divide(self.ex, L)
        self.eblk_b = np.floor_divide(self.ey, L)

    def in_code(self, x):
        ok = np.ones_like(x, dtype=bool)
        if self.xmin is not None:
            ok &= x >= self.xmin
        if self.xmax is not None:
            ok &= x < self.xmax
        return ok

    def _window(self, a, b):
        L, R = self.L, self.R
        x0, y0 = a * L, b * L
        wx = np.arange(x0 - R, x0 + L + R)
        wy = np.arange(y0 - R, y0 + L + R)
        wx = wx[self.in_code(wx)]
        X, Y = np.meshgrid(wx, wy, indexing="ij")          # lexicographic order of (x - x0, y - y0)
        vx, vy = X.ravel(), Y.ravel()
        nv = len(vx)
        node = {}
        for i in range(nv):
            node[(int(vx[i]), int(vy[i]))] = i
        inwin = lambda x, y: (x, y) in node
        # edges with >= 1 endpoint in the window, ordered by (left/lower endpoint, dir)
        cand = []
        xs = set(wx.tolist())
        for x in range(int(wx.min()) - 1, int(wx.max()) + 1):
            for y in range(int(wy.min()) - 1, int(wy.max()) + 1):
                for d in (0, 1):
                    u = (x, y)
                    v = (x + 1, y) if d == 0 else (x, y + 1)
                    if not (inwin(*u) or inwin(*v)):
                        continue
                    # both endpoints must be code vertices
                    if not (self.in_code(np.array([u[0]]))[0] and self.in_code(np.array([v[0]]))[0]):
                        continue
                    cand.append((u[0] - x0, u[1] - y0, d, u, v))
        cand.sort(key=lambda t: (t[0], t[1], t[2]))
        # relative signature: window vertices and candidate edges relative to the block origin (weights depend only
        # on relative coordinates since block origins are multiples of L)
        sig = (tuple((vx - x0).tolist()), tuple((vy - y0).tolist()), tuple((t[0], t[1], t[2]) for t in cand))
        fids = [self._eidx(u, d) for (_, _, d, u, v) in cand]
        if sig in self._pm_cache:
            pm, nn = self._pm_cache[sig]
        else:
            pm = pymatching.Matching()
            bnodes = []
            nn = nv
            for k, (_, _, d, u, v) in enumerate(cand):
                w = float(self.wtab[d, u[0] % L, u[1] % L])
                if inwin(*u) and inwin(*v):
                    pm.add_edge(node[u], node[v], weight=w, fault_ids={k})
                else:
                    ins = u if inwin(*u) else v
                    pm.add_edge(node[ins], nn, weight=w, fault_ids={k})
                    bnodes.append(nn)
                    nn += 1
            if bnodes:
                pm.set_boundary_nodes(set(bnodes))
            self._pm_cache[sig] = (pm, nn)
        return dict(pm=pm, vx=vx - self.x_lo, vy=vy - self.y_lo, nn=nn, fids=np.array(fids), nv=nv)

    def _eidx(self, u, d):
        x, y = u[0] - self.x_lo, u[1] - self.y_lo
        if d == 0:
            return int(self.hidx[x, y])
        return int(self.vidx[x, y])

    def sample_errors(self, rng, q):
        return (rng.random(self.m) < q).astype(np.uint8)

    def syndrome(self, E):
        """syndrome on the patch vertices (only valid away from open patch sides)."""
        D = np.zeros((self.nxp, self.nyp), np.uint8)
        h = E[: self.nh].reshape(self.nxp - 1, self.nyp)
        v = E[self.nh:].reshape(self.nxp, self.nyp - 1)
        D[:-1, :] ^= h
        D[1:, :] ^= h
        D[:, :-1] ^= v
        D[:, 1:] ^= v
        return D

    def bad(self, E):
        L = self.L
        D = self.syndrome(E)
        C0 = np.zeros(self.m, np.uint8)
        for (a, b), win in self.windows.items():
            s = np.zeros(win["nn"], np.uint8)
            s[: win["nv"]] = D[win["vx"], win["vy"]]
            c = win["pm"].decode(s)
            k = np.nonzero(c)[0]
            fid = win["fids"][k]
            own = (self.eblk_a[fid] == a) & (self.eblk_b[fid] == b)
            C0[fid[own]] ^= 1
        # residual at the target block's vertices
        cx, cy = self.cx, self.cy
        xs = slice(cx * L - self.x_lo, cx * L + L - self.x_lo)
        ys = slice(cy * L - self.y_lo, cy * L + L - self.y_lo)
        Dp = D ^ self.syndrome(C0)
        nres = int(Dp[xs, ys].sum())
        # long: BFS of F inside N_1(c) (clipped)
        F = E ^ C0
        n1x = sorted({a for a, b in self.n1})
        X0 = n1x[0] * L - self.x_lo
        X1 = (n1x[-1] + 1) * L - self.x_lo
        Y0 = (cy - 1) * L - self.y_lo
        Y1 = (cy + 2) * L - self.y_lo
        h = F[: self.nh].reshape(self.nxp - 1, self.nyp)[X0:X1 - 1, Y0:Y1].astype(bool)
        v = F[self.nh:].reshape(self.nxp, self.nyp - 1)[X0:X1, Y0:Y1 - 1].astype(bool)
        Mx, My = X1 - X0, Y1 - Y0
        reach = np.zeros((Mx, My), bool)
        tx0 = cx * L - self.x_lo - X0
        ty0 = cy * L - self.y_lo - Y0
        reach[tx0:tx0 + L, ty0:ty0 + L] = True
        while True:
            new = reach.copy()
            new[1:, :] |= reach[:-1, :] & h
            new[:-1, :] |= reach[1:, :] & h
            new[:, 1:] |= reach[:, :-1] & v
            new[:, :-1] |= reach[:, 1:] & v
            if np.array_equal(new, reach):
                break
            reach = new
        ix = np.arange(Mx)
        iy = np.arange(My)
        dx = np.maximum(np.maximum(tx0 - ix, ix - (tx0 + L - 1)), 0)
        dy = np.maximum(np.maximum(ty0 - iy, iy - (ty0 + L - 1)), 0)
        dist = np.maximum(dx[:, None], dy[None, :])
        maxreach = int(dist[reach].max())
        return dict(flag=nres > 0, long=maxreach >= L, nres=nres, reach=maxreach)


if __name__ == "__main__":
    import sys
    import time
    L, R, btype, q, n, seed = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    t = time.time()
    P = Patch(L, R, btype)
    t1 = time.time()
    rng = np.random.default_rng(seed)
    res = [P.bad(P.sample_errors(rng, q)) for _ in range(n)]
    print(f"{btype} L={L} R={R} q={q} n={n}: flag={sum(r['flag'] for r in res)} long={sum(r['long'] for r in res)} "
          f"bad={sum(r['flag'] or r['long'] for r in res)} build={t1 - t:.1f}s per-sample={(time.time() - t1) / n:.2f}s")
