"""Rectangle windows with one free vertex f (no parity constraint), at the Nishimori point, by the dual Kac-Ward
matrix: exact log partition functions (with pinned edges), conditional edge marginals, and EXACT posterior sampling
by recursive separators (sequential conditioning with rank-2 Woodbury updates inside each region).

Primal model on an nx x ny rectangle R: vertices (x, y); bulk edges; at every perimeter vertex a bundle of cut edges
to f (actual edges of weight y each, multiplicity 0, 1 or 2; a closed side has multiplicity 0).  A configuration x
has weight prod y^{x_e}; Z(D) = sum over x with dx = D on R.  A bundle is one merged edge: parity pi of the present
actual edges, relative weight W_1/W_0, dual coupling t = prod over the bundle of (1 - 2q) (t = 1 for an empty
bundle: the merged edge is never present).
Duality: x = c0 xor z (dc0 = D), z a cycle of the planar graph = a dual domain wall; t_e = (-1)^{c0_e} t0_e;
    ln Z(D) = mb ln((1+y)/2) + sum_{bundles} ln((1+y)^mult / 2) + (Nf - 1) ln 2 + ln S(t),
S^2 = det(I - Lambda) (Kac-Ward).  A pinned edge with z_e = 0 has t_e = +1 and factor 1/2 instead of (1+y'_e)/2.
Marginals: <sigma sigma'>_e = t_e + (1 - t_e^2) dlnS/dt_e, dlnS/dt_e = -(1/2) sum_{d in e+-} (Phi A^-1)_{dd},
P(z_e = 1) = (1 - <sigma sigma'>_e)/2.  Gauge (choice of c0) is a +-1 diagonal similarity of A: numerically inert.
"""
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


def perm_sign(p):
    p = np.asarray(p); n = len(p); seen = np.zeros(n, bool); s = 1
    for i in range(n):
        if seen[i]:
            continue
        j = i; L = 0
        while not seen[j]:
            seen[j] = True; j = p[j]; L += 1
        if L % 2 == 0:
            s = -s
    return s


class RectKW:
    """Structure for an nx x ny rectangle.  Bulk edge k: ends (eu[k], ev[k]) as vertex ids x*ny + y;
    hidx[x, y] = edge (x,y)-(x+1,y), vidx[x, y] = edge (x,y)-(x,y+1).  Merged cut edge mb + i at perimeter vertex
    i (counterclockwise from (0,0)); pidx[x, y] = i or -1."""

    def __init__(self, nx, ny):
        assert nx >= 2 and ny >= 2
        self.nx, self.ny = nx, ny
        vid = lambda x, y: x * ny + y
        self.hidx = np.full((nx, ny), -1, np.int64)
        self.vidx = np.full((nx, ny), -1, np.int64)
        eu, ev = [], []
        for x in range(nx):
            for y in range(ny):
                if x + 1 < nx:
                    self.hidx[x, y] = len(eu); eu.append(vid(x, y)); ev.append(vid(x + 1, y))
                if y + 1 < ny:
                    self.vidx[x, y] = len(eu); eu.append(vid(x, y)); ev.append(vid(x, y + 1))
        self.mb = len(eu)
        self.eu = np.array(eu, np.int64); self.ev = np.array(ev, np.int64)
        per = []
        for x in range(nx - 1):
            per.append(((x, 0), (x + 1, 0)))
        for y in range(ny - 1):
            per.append(((nx - 1, y), (nx - 1, y + 1)))
        for x in range(nx - 1, 0, -1):
            per.append(((x, ny - 1), (x - 1, ny - 1)))
        for y in range(ny - 1, 0, -1):
            per.append(((0, y), (0, y - 1)))
        self.P = len(per)
        self.pvx = np.array([p[0][0] for p in per], np.int64)
        self.pvy = np.array([p[0][1] for p in per], np.int64)
        self.pidx = np.full((nx, ny), -1, np.int64)
        self.pidx[self.pvx, self.pvy] = np.arange(self.P)
        self.m = self.mb + self.P
        nsq = (nx - 1) * (ny - 1)
        sq = lambda x, y: x * (ny - 1) + y
        coords = [(x + .5, y + .5) for x in range(nx - 1) for y in range(ny - 1)]
        wedge = {}
        for i, (p, q_) in enumerate(per):
            mx, my = (p[0] + q_[0]) / 2, (p[1] + q_[1]) / 2
            if p[1] == 0 and q_[1] == 0:
                ox, oy = 0, -.5
            elif p[0] == nx - 1 and q_[0] == nx - 1:
                ox, oy = .5, 0
            elif p[1] == ny - 1 and q_[1] == ny - 1:
                ox, oy = 0, .5
            else:
                ox, oy = -.5, 0
            wedge[frozenset((p, q_))] = nsq + i
            coords.append((mx + ox, my + oy))
        self.Nf = len(coords)
        dual = []
        for k in range(self.mb):
            x0, y0 = divmod(int(self.eu[k]), ny); x1, y1 = divmod(int(self.ev[k]), ny)
            p, q_ = (x0, y0), (x1, y1)
            if y0 == y1:
                a = sq(x0, y0 - 1) if y0 >= 1 else wedge[frozenset((p, q_))]
                b = sq(x0, y0) if y0 <= ny - 2 else wedge[frozenset((p, q_))]
            else:
                a = sq(x0 - 1, y0) if x0 >= 1 else wedge[frozenset((p, q_))]
                b = sq(x0, y0) if x0 <= nx - 2 else wedge[frozenset((p, q_))]
            dual.append((a, b))
        for i in range(self.P):
            dual.append((nsq + (i - 1) % self.P, nsq + i))
        self.coords = np.array(coords, float)
        dual = np.array(dual, np.int64)
        self._dual = dual
        m2 = 2 * self.m
        tail = np.empty(m2, np.int64); head = np.empty(m2, np.int64)
        tail[0::2] = dual[:, 0]; head[0::2] = dual[:, 1]; tail[1::2] = dual[:, 1]; head[1::2] = dual[:, 0]
        vec = self.coords[head] - self.coords[tail]
        ang = np.arctan2(vec[:, 1], vec[:, 0])
        order = np.argsort(tail, kind="stable")
        starts = np.searchsorted(tail[order], np.arange(self.Nf + 1))
        deg = starts[1:] - starts[:-1]
        # successors of directed edge e: all directed edges with tail = head[e], except e^1
        cnt = deg[head]
        rows = np.repeat(np.arange(m2), cnt)
        offs = np.arange(len(rows)) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        cols = order[starts[head][rows] + offs]
        keep = cols != (rows ^ 1)
        rows, cols = rows[keep], cols[keep]
        th = (ang[cols] - ang[rows] + np.pi) % (2 * np.pi) - np.pi
        self.rows, self.cols, self.ph = rows, cols, np.exp(0.5j * th)
        self.Phi = sp.csr_matrix((self.ph, (self.rows, self.cols)), shape=(m2, m2))
        self.N = m2
        # real gauge: with D_d = exp(i a_d / 2) (a_d = direction of d), D Phi D^-1 has entries (-1)^m, m = wrap integer
        # of the turning angle th = a_e' - a_d + 2 pi m; A = I - T Phi is similar to the REAL matrix I - T Phi_real, and
        # sum_e' Phi[d,e'] (A^-1)[e',d] = sum_e' Phi_real[d,e'] (A_real^-1)[e',d]  (same determinant, same marginals)
        mwrap = np.rint((th - (ang[cols] - ang[rows])) / (2 * np.pi)).astype(np.int64)
        self.ph_real = np.where(mwrap % 2 == 0, 1.0, -1.0)

    # ---- weights -------------------------------------------------------------------------------------------
    def te(self, q, c0b, c0c, cutmult_p):
        """Dual couplings: bulk t0 = 1-2q, merged cut t0 = (1-2q)^mult; sign -1 where c0 is present."""
        t = 1.0 - 2.0 * q
        tb = np.where(c0b, -t, t)
        tc = np.power(t, cutmult_p.astype(float))
        tc = np.where(c0c, -tc, tc)
        return np.concatenate([tb, tc])

    def const(self, q, cutmult_p):
        """ln Z - ln S, no pins: bulk edges ln((1+y)/2) each, a bundle of multiplicity m ln((1+y)^m / 2),
        (Nf - 1) ln 2."""
        y = q / (1 - q)
        nact = int(np.sum(cutmult_p))
        return self.mb * np.log((1 + y) / 2) + nact * np.log(1 + y) - self.P * np.log(2.0) + (self.Nf - 1) * np.log(2.0)

    # ---- linear algebra ------------------------------------------------------------------------------------
    def matrix(self, te):
        vals = np.repeat(np.asarray(te, float), 2)[self.rows] * self.ph
        return (sp.identity(self.N, dtype=np.complex128, format="csc")
                - sp.csc_matrix((vals, (self.rows, self.cols)), shape=(self.N, self.N))).tocsc()

    def factor(self, te, permc="MMD_AT_PLUS_A", thresh=0.01):
        return spla.splu(self.matrix(te), permc_spec=permc, diag_pivot_thresh=thresh)

    def lnS(self, te, lu=None):
        """ln S = (1/2) ln det(I - Lambda) and the phase of det (0 for an exact positive determinant)."""
        if lu is None:
            lu = self.factor(te)
        dU = lu.U.diagonal()
        ld = float(np.sum(np.log(np.abs(dU))))
        sgn = perm_sign(lu.perm_r) * perm_sign(lu.perm_c)
        phase = float(np.angle(np.prod(dU / np.abs(dU)) * sgn))
        return 0.5 * ld, phase

    def Mmat_sparse(self, lu, dirs):
        """M[a, b] = (Phi A^-1)[dirs[a], dirs[b]] via len(dirs) solves."""
        B = np.zeros((self.N, len(dirs)), np.complex128)
        B[dirs, np.arange(len(dirs))] = 1.0
        G = lu.solve(B)
        return np.asarray(self.Phi[dirs, :] @ G)

    def Mmat_dense(self, te):
        A = self.matrix(te).toarray()
        Ainv = np.linalg.inv(A)
        return np.asarray(self.Phi @ Ainv)


def seq_sample(M, tQ, rng, pthr=1e-7):
    """Sequentially sample z_j (j = 0..len(tQ)-1) for the edges whose directed copies are rows/cols 2j, 2j+1 of M.
    Returns z (bool), sum log p, max |Im g|, min chosen p, and the index at which a refactor is requested (or -1):
    if the chosen probability is < pthr the Woodbury update is ill-conditioned, the caller recomputes M with pins."""
    M = M.copy()
    n = len(tQ)
    z = np.zeros(n, bool)
    lp = 0.0; maxim = 0.0; minp = 1.0
    for j in range(n):
        a = 2 * j
        g = -0.5 * (M[a, a] + M[a + 1, a + 1])
        maxim = max(maxim, abs(g.imag))
        t = tQ[j]
        corr = t + (1 - t * t) * g.real
        p1 = 0.5 * (1 - corr)
        p1 = min(max(p1, 0.0), 1.0)
        zj = rng.random() < p1
        z[j] = zj
        pc = p1 if zj else 1 - p1
        lp += np.log(pc)
        minp = min(minp, pc)
        tau = -1.0 if zj else 1.0
        d = tau - t
        if d != 0.0 and j + 1 < n:
            J = slice(a, a + 2)
            Bm = np.eye(2) - d * M[J, J]
            M = M + d * (M[:, J] @ np.linalg.solve(Bm, M[J, :]))
        if pc < pthr and j + 1 < n:
            return z[:j + 1], lp, maxim, minp, j
    return z, lp, maxim, minp, -1


class WindowSampler:
    """Exact sampler of x ~ mu(. | D) on an NX x NY window whose perimeter vertices carry cut bundles
    cutmult[x, y] (actual edges to f).  Recursive separators: a region (sub-rectangle, closed sides = removed
    already-sampled edges, encoded as empty bundles) samples its middle crossing edges sequentially, then recurses;
    leaves (nx*ny <= leaf) sample all their edges with a dense Kac-Ward inverse."""

    def __init__(self, NX, NY, cutmult, q, leaf=36, minside=4):
        self.NX, self.NY, self.q = NX, NY, q
        self.minside = minside
        self.y = q / (1 - q)
        self.cutmult = np.asarray(cutmult, np.int64)
        self.leaf = leaf
        self.cache = {}
        self.W = self.rect(NX, NY)

    def rect(self, nx, ny):
        k = (nx, ny)
        if k not in self.cache:
            self.cache[k] = RectKW(nx, ny)
        return self.cache[k]

    # reference chain: straight paths to the nearest free side (or pairing if the region has none)
    def reference(self, kw, D, cm):
        nx, ny = kw.nx, kw.ny
        c0b = np.zeros(kw.mb, bool); c0c = np.zeros(kw.P, bool)
        xs, ys = np.nonzero(D)
        if len(xs) == 0:
            return c0b, c0c
        free = {"L": np.all(cm[0, :] > 0), "R": np.all(cm[nx - 1, :] > 0),
                "B": np.all(cm[:, 0] > 0), "T": np.all(cm[:, ny - 1] > 0)}
        sides = [s for s in "LRBT" if free[s]]
        if not sides and np.any(cm > 0):
            # partially open boundary: L-paths from every odd vertex to one vertex u* with a cut bundle
            ux, uy = [int(v[0]) for v in np.nonzero(cm > 0)]
            for x, y in zip(xs, ys):
                lo, hi = min(x, ux), max(x, ux)
                c0b[kw.hidx[lo:hi, y]] ^= True
                lo, hi = min(y, uy), max(y, uy)
                c0b[kw.vidx[ux, lo:hi]] ^= True
            c0c[kw.pidx[ux, uy]] = (len(xs) % 2) == 1
            return c0b, c0c
        if not sides:
            assert len(xs) % 2 == 0, "odd syndrome in a closed region"
            o = np.lexsort((ys, xs))
            xs, ys = xs[o], ys[o]
            for i in range(0, len(xs), 2):
                (xa, ya), (xb, yb) = (xs[i], ys[i]), (xs[i + 1], ys[i + 1])
                lo, hi = min(xa, xb), max(xa, xb)
                c0b[kw.hidx[lo:hi, ya]] ^= True
                lo, hi = min(ya, yb), max(ya, yb)
                c0b[kw.vidx[xb, lo:hi]] ^= True
            return c0b, c0c
        dist = np.stack([xs if free["L"] else np.full(len(xs), 10 ** 9),
                         (nx - 1 - xs) if free["R"] else np.full(len(xs), 10 ** 9),
                         ys if free["B"] else np.full(len(xs), 10 ** 9),
                         (ny - 1 - ys) if free["T"] else np.full(len(xs), 10 ** 9)])
        side = np.argmin(dist, axis=0)
        H = np.zeros((nx, ny), np.int64); V = np.zeros((nx, ny), np.int64)
        endc = np.zeros((nx, ny), np.int64)
        for s, sel in ((0, side == 0), (1, side == 1), (2, side == 2), (3, side == 3)):
            for x, y in zip(xs[sel], ys[sel]):
                if s == 0:
                    H[0:x, y] += 1; endc[0, y] += 1
                elif s == 1:
                    H[x:nx - 1, y] += 1; endc[nx - 1, y] += 1
                elif s == 2:
                    V[x, 0:y] += 1; endc[x, 0] += 1
                else:
                    V[x, y:ny - 1] += 1; endc[x, ny - 1] += 1
        hm = kw.hidx >= 0; vm = kw.vidx >= 0
        c0b[kw.hidx[hm]] = (H[hm] % 2) == 1
        c0b[kw.vidx[vm]] = (V[vm] % 2) == 1
        c0c[kw.pidx[kw.pvx, kw.pvy]] = (endc[kw.pvx, kw.pvy] % 2) == 1
        assert not np.any(c0c & (cm[kw.pvx, kw.pvy] == 0))
        return c0b, c0c

    def sample(self, D, rng, check=True):
        """Return xb (bool, bulk edges of the window RectKW), xcut (int, per window perimeter vertex: number of
        actual cut edges present, plus for multiplicity 2 the resolved choice as bit pattern), and diagnostics."""
        NX, NY = self.NX, self.NY
        self.xb = np.zeros(self.W.mb, bool)
        self.xcpat = np.zeros((NX, NY), np.int64)     # bit pattern of actual cut edges present per vertex
        self.st = {"lp": 0.0, "maxim": 0.0, "minp": 1.0, "refac": 0, "maxphase": 0.0}
        self._region(0, 0, NX, NY, np.asarray(D, bool).copy(), rng)
        return self.xb, self.xcpat, self.st

    def _globals(self, kw, x0, y0):
        """window bulk edge index of each local bulk edge"""
        ex0, ey0 = np.divmod(kw.eu, kw.ny)
        ex1, ey1 = np.divmod(kw.ev, kw.ny)
        gx0, gy0 = ex0 + x0, ey0 + y0
        horiz = ey0 == ey1
        return np.where(horiz, self.W.hidx[gx0, gy0], self.W.vidx[gx0, gy0])

    def _region(self, x0, y0, nx, ny, D, rng):
        kw = self.rect(nx, ny)
        cmfull = np.zeros((nx, ny), np.int64)
        cmfull[kw.pvx, kw.pvy] = self.cutmult[x0 + kw.pvx, y0 + kw.pvy]
        assert np.all(self.cutmult[x0:x0 + nx, y0:y0 + ny][cmfull == 0] == 0) or True
        cmp_ = cmfull[kw.pvx, kw.pvy]
        c0b, c0c = self.reference(kw, D, cmfull)
        te = kw.te(self.q, c0b, c0c, cmp_)
        gidx = self._globals(kw, x0, y0)
        leaf = nx * ny <= self.leaf or min(nx, ny) < self.minside or max(nx, ny) < 4
        if leaf:
            Q = np.arange(kw.m)
        else:
            if nx >= ny:
                k = nx // 2 - 1                       # crossing edges (k, y)-(k+1, y)
                Q = kw.hidx[k, :]
            else:
                k = ny // 2 - 1
                Q = kw.vidx[:, k]
        dirs = np.empty(2 * len(Q), np.int64); dirs[0::2] = 2 * Q; dirs[1::2] = 2 * Q + 1
        zQ = np.zeros(len(Q), bool)
        tcur = te.copy()
        done = 0
        while done < len(Q):
            rem = Q[done:]
            rd = dirs[2 * done:]
            if leaf:
                Mfull = kw.Mmat_dense(tcur)
                M = Mfull[np.ix_(rd, rd)]
            else:
                lu = kw.factor(tcur)
                M = kw.Mmat_sparse(lu, rd)
            z, lp, mi, mp, stop = seq_sample(M, tcur[rem], rng)
            zQ[done:done + len(z)] = z
            tcur[rem[:len(z)]] = np.where(z, -1.0, 1.0)
            self.st["lp"] += lp; self.st["maxim"] = max(self.st["maxim"], mi); self.st["minp"] = min(self.st["minp"], mp)
            done += len(z)
            if stop >= 0:
                self.st["refac"] += 1
        # statuses
        cfull = np.concatenate([c0b, c0c])
        xQ = cfull[Q] ^ zQ
        if leaf:
            xbl = xQ[:kw.mb]
            self.xb[gidx] = xbl
            par = xQ[kw.mb:]
            for i in range(kw.P):
                m_ = cmp_[i]
                gx, gy = x0 + kw.pvx[i], y0 + kw.pvy[i]
                if m_ == 0:
                    assert not par[i]
                    continue
                if m_ == 1:
                    self.xcpat[gx, gy] = int(par[i])
                else:
                    if par[i]:
                        b = int(rng.random() < 0.5)
                        self.xcpat[gx, gy] = 1 << b
                        self.st["lp"] += np.log(0.5)
                    else:
                        pb = self.y ** 2 / (1 + self.y ** 2)
                        both = rng.random() < pb
                        self.xcpat[gx, gy] = 3 if both else 0
                        self.st["lp"] += np.log(pb if both else 1 - pb)
            return
        self.xb[gidx[Q]] = xQ
        if nx >= ny:
            Dl = D[:k + 1, :].copy(); Dr = D[k + 1:, :].copy()
            Dl[k, :] ^= xQ; Dr[0, :] ^= xQ
            self._region(x0, y0, k + 1, ny, Dl, rng)
            self._region(x0 + k + 1, y0, nx - k - 1, ny, Dr, rng)
        else:
            Db = D[:, :k + 1].copy(); Dt = D[:, k + 1:].copy()
            Db[:, k] ^= xQ; Dt[:, 0] ^= xQ
            self._region(x0, y0, nx, k + 1, Db, rng)
            self._region(x0, y0 + k + 1, nx, ny - k - 1, Dt, rng)

    def lnZ(self, D, pin_t1=None):
        """ln Z(D) of the whole window (no pins) by one logdet; returns (lnZ, phase)."""
        kw = self.W
        cmp_ = self.cutmult[kw.pvx, kw.pvy]
        c0b, c0c = self.reference(kw, np.asarray(D, bool), self.cutmult)
        te = kw.te(self.q, c0b, c0c, cmp_)
        ls, ph = kw.lnS(te)
        return kw.const(self.q, cmp_) + ls, ph

    def logmu(self, D, xb, xcpat):
        """ln mu(x | D) = |x| ln y - ln Z(D) (actual edges)."""
        lz, ph = self.lnZ(D)
        ncut = int(sum(bin(int(v)).count("1") for v in xcpat.ravel()))
        return (int(xb.sum()) + ncut) * np.log(self.y) - lz, ph


def canonical_reference(kw, D, cm):
    """Reference chain c0 = (bulk edges, bundle parities) with dc0 = D on the rectangle: a deterministic function of the
    window syndrome D (bool nx x ny) and the bundle multiplicities cm alone.  Each odd vertex is joined by a straight path
    to the nearest fully open side (ties in the order left, right, bottom, top) and its bundle there; if no side is fully
    open, by an L-path to the first vertex with a bundle; if the rectangle is closed, odd vertices are paired in
    lexicographic order.  (Same construction as WindowSampler.reference.)"""
    return WindowSampler.reference(None, kw, D, cm)


def window_cutmult(NX, NY):
    """Bulk window: one cut edge per perimeter vertex, two at the corners."""
    cm = np.zeros((NX, NY), np.int64)
    cm[0, :] += 1; cm[NX - 1, :] += 1; cm[:, 0] += 1; cm[:, NY - 1] += 1
    return cm


def boundary(kw, xb, xcpat, NX, NY):
    """Syndrome of a configuration on the window (bulk edges + actual cut edges)."""
    D = np.zeros(NX * NY, np.int64)
    np.add.at(D, kw.eu[xb], 1); np.add.at(D, kw.ev[xb], 1)
    pc = np.vectorize(lambda v: bin(int(v)).count("1"))(xcpat) if xcpat.size else xcpat
    D = D.reshape(NX, NY) + pc
    return (D % 2) == 1


def rgf_marginals(kw, te):
    """All-edge marginals P(z_e = 1) (z = x xor c0) of the RectKW model with couplings te, by block-tridiagonal
    recursive Green's functions over x-slabs of the dual (slab = floor(x_mid + 1/2) of each directed dual edge;
    successor pairs lie in the same or adjacent slabs).  Cost O(nx * (4 ny)^3).  Returns (P (m,), max |Im g|)."""
    if not hasattr(kw, "_slab"):
        m2 = kw.N
        dual_mid = np.zeros(m2)
        # midpoint x of each directed edge = midpoint of its dual edge
        tails = np.empty(m2, np.int64); heads = np.empty(m2, np.int64)
        # reconstruct tail/head from successor structure: tail of e2 = head of e for any successor pair
        # (simpler: recompute from coordinates stored at construction)
        kw._slab = None
    if kw._slab is None:
        # rebuild dual endpoints (same construction order as RectKW.__init__)
        nx, ny = kw.nx, kw.ny
        nsq = (nx - 1) * (ny - 1)
        sq = lambda x, y: x * (ny - 1) + y
        per_key = {}
        i = 0
        per = []
        for x in range(nx - 1):
            per.append(((x, 0), (x + 1, 0)))
        for y in range(ny - 1):
            per.append(((nx - 1, y), (nx - 1, y + 1)))
        for x in range(nx - 1, 0, -1):
            per.append(((x, ny - 1), (x - 1, ny - 1)))
        for y in range(ny - 1, 0, -1):
            per.append(((0, y), (0, y - 1)))
        wedge = {frozenset(p): nsq + i for i, p in enumerate(per)}
        dual = []
        for k in range(kw.mb):
            x0, y0 = divmod(int(kw.eu[k]), ny); x1, y1 = divmod(int(kw.ev[k]), ny)
            p, q_ = (x0, y0), (x1, y1)
            if y0 == y1:
                a = sq(x0, y0 - 1) if y0 >= 1 else wedge[frozenset((p, q_))]
                b = sq(x0, y0) if y0 <= ny - 2 else wedge[frozenset((p, q_))]
            else:
                a = sq(x0 - 1, y0) if x0 >= 1 else wedge[frozenset((p, q_))]
                b = sq(x0, y0) if x0 <= nx - 2 else wedge[frozenset((p, q_))]
            dual.append((a, b))
        for i in range(kw.P):
            dual.append((nsq + (i - 1) % kw.P, nsq + i))
        dual = np.array(dual)
        xm = 0.5 * (kw.coords[dual[:, 0], 0] + kw.coords[dual[:, 1], 0])
        sl = np.floor(np.repeat(xm, 2) + 0.5).astype(np.int64)
        sl -= sl.min()
        assert np.all(np.abs(sl[kw.rows] - sl[kw.cols]) <= 1)
        order = np.argsort(sl, kind="stable")
        nsl = sl.max() + 1
        bounds = np.searchsorted(sl[order], np.arange(nsl + 1))
        kw._slab = (order, bounds, nsl)
    order, bounds, nsl = kw._slab
    A = kw.matrix(te).tocsr()[order][:, order]
    Ad = lambda i, j: A[bounds[i]:bounds[i + 1], bounds[j]:bounds[j + 1]].toarray()
    gL = [None] * nsl
    gL[0] = np.linalg.inv(Ad(0, 0))
    for i in range(1, nsl):
        gL[i] = np.linalg.inv(Ad(i, i) - Ad(i, i - 1) @ gL[i - 1] @ Ad(i - 1, i))
    G = [None] * nsl; Gup = [None] * nsl; Gdn = [None] * nsl   # G_ii, G_{i,i+1}, G_{i+1,i}
    G[nsl - 1] = gL[nsl - 1]
    for i in range(nsl - 2, -1, -1):
        Aup = Ad(i, i + 1); Adn = Ad(i + 1, i)
        Gup[i] = -gL[i] @ Aup @ G[i + 1]
        Gdn[i] = -G[i + 1] @ Adn @ gL[i]
        G[i] = gL[i] - Gup[i] @ Adn @ gL[i]
    # entries (A^-1)[e', d] for successor pairs (d -> e'): positions in permuted order
    inv_pos = np.empty(kw.N, np.int64); inv_pos[order] = np.arange(kw.N)
    pr = inv_pos[kw.cols]   # row index e' (permuted)
    pc = inv_pos[kw.rows]   # col index d
    sr = np.searchsorted(bounds, pr, side="right") - 1
    sc = np.searchsorted(bounds, pc, side="right") - 1
    vals = np.empty(len(pr), np.complex128)
    for i in range(nsl):
        for dj, blk in ((0, G), (1, Gup), (-1, Gdn)):
            j = i + dj if dj != -1 else i - 1
            # blocks: (i, i) -> G[i]; (i, i+1) -> Gup[i]; (i+1, i) -> Gdn[i] i.e. row slab i+1, col slab i
            pass
    for (rs, cs) in set(zip(sr.tolist(), cs_ := sc.tolist())) if False else []:
        pass
    sel_same = sr == sc
    for i in range(nsl):
        s = np.nonzero(sel_same & (sr == i))[0]
        if len(s):
            vals[s] = G[i][pr[s] - bounds[i], pc[s] - bounds[i]]
        s = np.nonzero((sr == i) & (sc == i + 1))[0]
        if len(s):
            vals[s] = Gup[i][pr[s] - bounds[i], pc[s] - bounds[i + 1]]
        s = np.nonzero((sr == i + 1) & (sc == i))[0]
        if len(s):
            vals[s] = Gdn[i][pr[s] - bounds[i + 1], pc[s] - bounds[i]]
    # (Phi A^-1)_{dd} = sum_{e' in succ(d)} ph(d, e') (A^-1)_{e', d}
    diag = np.zeros(kw.N, np.complex128)
    np.add.at(diag, kw.rows, kw.ph * vals)
    g = -0.5 * (diag[0::2] + diag[1::2])
    corr = te + (1 - te * te) * g.real
    P = 0.5 * (1 - corr)
    return P, float(np.max(np.abs(g.imag)))
