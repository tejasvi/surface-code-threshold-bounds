"""REDACTED_NAME: windowed matching decoder, code capacity (iid flips q on the square lattice, bulk).

Geometry (lattice units, vertices = checks (x, y) in Z^2; edges h(x,y) = (x,y)-(x+1,y), v(x,y) = (x,y)-(x,y+1)):
- blocks c = [aL, aL+L) x [bL, bL+L); block c OWNS the edges whose left/lower endpoint lies in c;
- window W_c = vertices within l_inf distance R of c (side Wd = L + 2R); window graph = edges with both ends in W_c plus
  every cut edge as an edge to its own outside vertex, all outside vertices being PyMatching boundary nodes (free BC);
- weights w_e = 1 + eta * u(x mod L, y mod L, dir) with a FIXED table u (seed wseed): block-periodic, so every bulk
  window has the same relative graph; node numbering is canonical (row-major in window coordinates), hence the window
  decoder is translation covariant and deterministic;
- stage 1: C_0 = union over blocks c of (window-c output restricted to the edges owned by c); residual D' = D xor dC_0;
  F = E xor C_0.
Bad event of a bulk block c (reach r = L - 1):
  flagged(c) = D' has a vertex in c;
  long(c)    = some F-path from a vertex of c, inside N_1(c) (the 3x3 blocks around c), reaches the outer vertex
               layer of N_1(c) (l_inf distance L from c).
Both are functions of the errors within l_inf distance L + R (+1 for the cut edges) of c: one sample = errors on the
patch N_1(c) + R + 1 and the 9 window decodes of the blocks of N_1(c).
"""
import numpy as np
import pymatching


def weight_table(L, eta, wseed):
    """u[dir, x mod L, y mod L] in [-1, 1]; dir 0 = horizontal, 1 = vertical."""
    rng = np.random.default_rng(wseed)
    return 1.0 + eta * rng.uniform(-1.0, 1.0, size=(2, L, L))


class WindowGraph:
    """Relative window graph for block-aligned windows (window origin = block origin - R)."""

    def __init__(self, L, R, wtab):
        self.L, self.R = L, R
        Wd = L + 2 * R
        self.Wd = Wd
        nin = Wd * Wd
        # relative edges: (dir, i, j) with left/lower endpoint (i, j) in window coords, i, j in [-1, Wd-1]
        rel = []
        for i in range(Wd - 1):              # internal horizontal
            for j in range(Wd):
                rel.append((0, i, j))
        for i in range(Wd):                  # internal vertical
            for j in range(Wd - 1):
                rel.append((1, i, j))
        ncut0 = len(rel)
        for j in range(Wd):                  # cut: left, right
            rel.append((0, -1, j))
            rel.append((0, Wd - 1, j))
        for i in range(Wd):                  # cut: bottom, top
            rel.append((1, i, -1))
            rel.append((1, i, Wd - 1))
        self.rel = np.array(rel, np.int64)
        self.ninternal = ncut0
        pm = pymatching.Matching()
        nout = 0
        bnodes = []
        for k, (dr, i, j) in enumerate(rel):
            w = float(wtab[dr, (i - R) % L, (j - R) % L])
            if dr == 0:
                a, b = (i, j), (i + 1, j)
            else:
                a, b = (i, j), (i, j + 1)
            ina = 0 <= a[0] < Wd and 0 <= a[1] < Wd
            inb = 0 <= b[0] < Wd and 0 <= b[1] < Wd
            if ina and inb:
                pm.add_edge(a[0] * Wd + a[1], b[0] * Wd + b[1], weight=w, fault_ids={k})
            else:
                ins = a if ina else b
                o = nin + nout
                nout += 1
                bnodes.append(o)
                pm.add_edge(ins[0] * Wd + ins[1], o, weight=w, fault_ids={k})
        pm.set_boundary_nodes(set(bnodes))
        self.pm = pm
        self.nnodes = nin + nout
        self.nedges = len(rel)

    def decode(self, wsyn):
        """wsyn: (Wd, Wd) uint8 window syndrome -> uint8 array over relative edges."""
        s = np.zeros(self.nnodes, np.uint8)
        s[: self.Wd * self.Wd] = wsyn.reshape(-1)
        c = self.pm.decode(s)
        out = np.zeros(self.nedges, np.uint8)
        out[: len(c)] = c
        return out


class Patch:
    """Errors on the patch around a central bulk block; vertex coords x, y in [-1, S], S = 3L + 2R.
    Central block c = [x0, x0 + L)^2 with x0 = L + R; N_1(c) = [R, R + 3L)^2."""

    def __init__(self, L, R):
        self.L, self.R = L, R
        self.S = S = 3 * L + 2 * R
        self.x0 = L + R
        # H[x+1, y+1] for x in [-1, S-1], y in [-1, S]; V[x+1, y+1] for x in [-1, S], y in [-1, S-1]
        self.Hshape = (S + 1, S + 2)
        self.Vshape = (S + 2, S + 1)

    def sample(self, rng, q):
        H = (rng.random(self.Hshape) < q).astype(np.uint8)
        V = (rng.random(self.Vshape) < q).astype(np.uint8)
        return H, V

    def syndrome(self, H, V):
        """D[x, y] for inner vertices x, y in [0, S)."""
        S = self.S
        return (H[0:S, 1:S + 1] ^ H[1:S + 1, 1:S + 1] ^ V[1:S + 1, 0:S] ^ V[1:S + 1, 1:S + 1])


def stage1_central(patch, wg, H, V):
    """Commit C_0 on the edges owned by the 9 blocks of N_1(c).  Returns (C0H, C0V) on the patch arrays (only owned
    edges of N_1(c) filled) and the syndrome D."""
    L, R, S = patch.L, patch.R, patch.S
    D = patch.syndrome(H, V)
    C0H = np.zeros_like(H)
    C0V = np.zeros_like(V)
    rel = wg.rel
    Wd = wg.Wd
    for a in (-1, 0, 1):
        for b in (-1, 0, 1):
            X = patch.x0 + a * L
            Y = patch.x0 + b * L
            ox, oy = X - R, Y - R                     # window origin (inner coords, >= 0)
            wsyn = D[ox:ox + Wd, oy:oy + Wd]
            corr = wg.decode(wsyn)
            k = np.nonzero(corr)[0]
            dr, i, j = rel[k, 0], rel[k, 1], rel[k, 2]
            gx, gy = ox + i, oy + j                    # global left/lower endpoint
            own = (gx >= X) & (gx < X + L) & (gy >= Y) & (gy < Y + L)
            hk = own & (dr == 0)
            vk = own & (dr == 1)
            C0H[gx[hk] + 1, gy[hk] + 1] ^= 1
            C0V[gx[vk] + 1, gy[vk] + 1] ^= 1
    return C0H, C0V, D


def bad_events(patch, H, V, C0H, C0V, D):
    """flagged(c), long(c), plus diagnostics: number of residual defects in c, max l_inf reach of F from c."""
    L, S = patch.L, patch.S
    x0 = patch.x0
    # residual at vertices of c: D xor deg_{C0}
    xs = slice(x0, x0 + L)
    deg = (C0H[x0:x0 + L, x0 + 1:x0 + L + 1] ^ C0H[x0 + 1:x0 + L + 1, x0 + 1:x0 + L + 1]
           ^ C0V[x0 + 1:x0 + L + 1, x0:x0 + L] ^ C0V[x0 + 1:x0 + L + 1, x0 + 1:x0 + L + 1])
    Dp = D[xs, xs] ^ deg
    nres = int(Dp.sum())
    # F on edges with both endpoints in N_1(c) = [n0, n1)^2, n0 = x0 - L, n1 = x0 + 2L
    n0, n1 = x0 - L, x0 + 2 * L
    FH = H ^ C0H
    FV = V ^ C0V
    fh = FH[n0 + 1:n1, n0 + 1:n1 + 1].astype(bool)     # h(x,y), x in [n0, n1-2], y in [n0, n1-1]
    fv = FV[n0 + 1:n1 + 1, n0 + 1:n1].astype(bool)     # v(x,y), x in [n0, n1-1], y in [n0, n1-2]
    N = n1 - n0
    # BFS (frontier sweeps with numpy) from the vertices of c
    reach = np.zeros((N, N), bool)
    reach[L:2 * L, L:2 * L] = True
    while True:
        new = reach.copy()
        new[1:, :] |= reach[:-1, :] & fh                # move right along h(x,y): (x,y)->(x+1,y)
        new[:-1, :] |= reach[1:, :] & fh                # move left
        new[:, 1:] |= reach[:, :-1] & fv                # move up
        new[:, :-1] |= reach[:, 1:] & fv                # move down
        if np.array_equal(new, reach):
            break
        reach = new
    # l_inf distance from c of reached vertices
    ix = np.arange(N)
    dx = np.maximum(np.maximum(L - ix, ix - (2 * L - 1)), 0)
    dist = np.maximum(dx[:, None], dx[None, :])
    maxreach = int(dist[reach].max())
    long_ = maxreach >= L
    return dict(flag=nres > 0, long=bool(long_), nres=nres, reach=maxreach)


def run(L, R, q, nsamp, seed, eta=0.02, wseed=12345):
    wtab = weight_table(L, eta, wseed)
    wg = WindowGraph(L, R, wtab)
    patch = Patch(L, R)
    rng = np.random.default_rng(seed)
    out = []
    for _ in range(nsamp):
        H, V = patch.sample(rng, q)
        C0H, C0V, D = stage1_central(patch, wg, H, V)
        out.append(bad_events(patch, H, V, C0H, C0V, D))
    return out


if __name__ == "__main__":
    import sys
    import time
    L, R, q, n, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    t = time.time()
    res = run(L, R, q, n, seed)
    fl = sum(r["flag"] for r in res)
    lo = sum(r["long"] for r in res)
    bad = sum(r["flag"] or r["long"] for r in res)
    print(f"L={L} R={R} q={q} n={n} flag={fl} long={lo} bad={bad} t={time.time() - t:.1f}s")
    print("reach hist", np.bincount([r["reach"] for r in res]))
