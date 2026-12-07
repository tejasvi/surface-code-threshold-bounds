"""developer 5 T2 bound for decoder S3 in 3D (final engine): exact metric norm, exact landing (inclusion-exclusion over the
fan), exact witness walk counts (FFT), corrected link accounting, signed height tilt s for the decay rate.
  r(lam, s) = J(lam, s) * F(lam, s)
  J(lam, s) = sum_{D' in Z^3, |D'|_inf >= a1+2-D} exp(-lam N(D') + s D'_Y)
  route units tilted by exp(lam*kappa*N(v) + s v_Y); witness branches, leaves, excursions untilted
  F = exp(lam*off) eps [Wit_on + Lnd_m eps T1 Wit_off/(1-V0)] / (1-V)^2,  off = (1+kappa) D nu   (c0 = 0, checked)
T1 (corrected): V1(s) = eps T1(s) (eps T0 + U0(s)/(1-U0(s))) <= target, T1(s) = sum_{S1} e^{s v_Y}, U0(s) = eps sum_{S0} e^{s v_Y}.
Coordinates (t, X, Y); failure = crossing in Y."""
import itertools, math, sys
import numpy as np
from numpy.fft import rfftn, irfftn
from scipy.spatial import ConvexHull

sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import norm3d
from landing_exact import par_points

EY = np.array([0.0, 0.0, 1.0])


class Landing:
    """exact sum over Z^3 of exp(-lam N(D) + s D_Y) (fan inclusion-exclusion); requires lam w_j - s g_jY > 0."""

    def __init__(self, nm):
        E = np.array([e for e, w in nm.edges], int)
        W = np.array([w for e, w in nm.edges], float)
        gens = np.vstack([E, -E])
        wts = np.concatenate([W, W])
        P = gens / wts[:, None]
        hull = ConvexHull(P)
        self.cones = []      # (theta, points, generator matrix)
        faces, rays = {}, {}
        for simp in hull.simplices:
            th = np.linalg.solve(P[simp], np.ones(3))
            self.cones.append((th, par_points(gens[simp], True), gens[simp].astype(float)))
            for a, b in itertools.combinations(sorted(simp), 2):
                faces.setdefault((a, b), th)
            for a in simp:
                rays[a] = th
        for (a, b), th in faces.items():
            self.cones.append((th, par_points(gens[[a, b]], True), gens[[a, b]].astype(float)))
        for a, th in rays.items():
            self.cones.append((th, gens[[a]].astype(float), gens[[a]].astype(float)))

    def full(self, lam, s=0.0):
        tot = 1.0
        for th, pts, G in self.cones:
            lin = lam * th - s * EY
            den = G @ lin
            if np.any(den <= 0):
                return math.inf
            tot += np.sum(np.exp(-pts @ lin)) / np.prod(1 - np.exp(-den))
        return float(tot)


class Engine:
    LAMS = np.geomspace(1e-3, 0.08, 64)

    def __init__(self, nm, D, a0, a1, kappa=1.05, nmax=9):
        self.nm, self.D, self.a0, self.a1, self.kappa = nm, D, a0, a1, kappa
        self.A0, self.A1 = D - 1 + a0, D - 1 + a1
        self.Sw1 = a1 + 2 - D
        corners = np.array(list(itertools.product((-1, 1), repeat=3)), float)
        self.nu = float(np.max(nm.Nb(corners)))
        self.off = (1 + kappa) * D * self.nu
        R = max(self.A1, self.Sw1) + 1
        r = np.arange(-R, R + 1)
        g = np.meshgrid(r, r, r, indexing="ij")
        linf = np.max([abs(x) for x in g], axis=0)
        Nbv = nm.Nb(np.stack(g, -1))
        Y = g[2]
        m0 = (linf >= D) & (linf <= self.A0)
        m1 = (linf >= D) & (linf <= self.A1)
        self.n0, self.y0 = Nbv[m0], Y[m0]
        self.n1, self.y1 = Nbv[m1], Y[m1]
        mi = linf < self.Sw1
        self.ni, self.yi = Nbv[mi], Y[mi]
        self.T0, self.T1 = int(m0.sum()), int(m1.sum())
        self.land = Landing(nm)
        self.nmax = nmax
        G = 2 * nmax * self.A0 + 2
        self.G = G
        rr = np.arange(G)
        rr = np.where(rr > G // 2, rr - G, rr)
        gq = np.meshgrid(rr, rr, rr, indexing="ij")
        lq = np.max([abs(x) for x in gq], axis=0)
        self.s0mask = (lq >= D) & (lq <= self.A0)
        self.Nq = np.where(self.s0mask, nm.Nb(np.stack(gq, -1)), 0.0)
        self.Yq = gq[2].astype(float)
        self.outer = lq >= self.Sw1
        self.F0 = rfftn(self.s0mask.astype(float), axes=(0, 1, 2))
        self.Mcache = {}

    def T0t(self, lam, s=0.0):
        return float(np.sum(np.exp(lam * self.kappa * self.n0 + s * self.y0)))

    def T1t(self, lam, s=0.0):
        return float(np.sum(np.exp(lam * self.kappa * self.n1 + s * self.y1)))

    def J(self, lam, s=0.0):
        full = self.land.full(lam, s)
        return full - float(np.sum(np.exp(-lam * self.ni + s * self.yi)))

    def M(self, lam, s=0.0):
        key = (round(float(lam), 14), round(float(s), 14))
        if key in self.Mcache:
            return self.Mcache[key]
        wl = np.where(self.s0mask, np.exp(lam * self.kappa * self.Nq + s * self.Yq), 0.0)
        Fl = rfftn(wl, axes=(0, 1, 2))
        M = np.zeros((self.nmax + 1, self.nmax + 1))
        Pa = np.ones_like(Fl)
        for a in range(self.nmax + 1):
            Q = Pa.copy()
            for c in range(self.nmax + 1 - a):
                if a + c > 0 and (a + c) * self.A0 >= self.Sw1:
                    f = irfftn(Q, s=(self.G,) * 3, axes=(0, 1, 2))
                    M[a, c] = float(np.sum(f[self.outer]))
                Q = Q * self.F0
            Pa = Pa * Fl
        self.Mcache[key] = M
        return M

    def parts(self, eps, lam, s=0.0):
        T0, T1 = self.T0, self.T1
        T0tl = self.T0t(lam, s)
        U0t = eps * T0tl
        U00 = eps * T0
        if U0t >= 1 or U00 >= 1:
            return None
        Lnd = eps * T0 + U0t / (1 - U0t)
        V = eps * self.T1t(lam, s) * Lnd
        V0 = eps * T1 * (eps * T0 + U00 / (1 - U00))
        if V >= 1 or V0 >= 1:
            return None
        J = self.J(lam, s)
        if not math.isfinite(J):
            return None
        W0 = 1 / (1 - U0t)
        B0 = 1 / (1 - U00)
        M = self.M(lam, s)
        M0 = self.M(0.0, 0.0)
        n = self.nmax
        ai, ci = np.meshgrid(np.arange(n + 1), np.arange(n + 1), indexing="ij")
        S_on = float(np.sum(np.where(ai + ci <= n, eps ** (ai + ci) * M, 0.0)))
        x, y = U0t, U00
        tail = 0.0
        for m in range(n + 1, n + 4000):
            term = sum(x ** a * y ** (m - a) for a in range(m + 1))
            tail += term
            if term < 1e-30 * max(tail, 1e-300):
                break
        S_on += tail
        S_off = float(np.sum([eps ** c * M0[0, c] for c in range(n + 1)])) + y ** (n + 1) / (1 - y)
        Wit_on, Wit_off = W0 * S_on, S_off
        Lnd_m = (1 / (1 - U0t) ** 2 - 1) * B0 + eps * T0 + B0 - 1
        Fa = eps * Wit_on / (1 - V) ** 2
        Fb = eps * Lnd_m / (1 - V) ** 2 * eps * T1 * Wit_off / (1 - V0)
        F = math.exp(lam * self.off) * (Fa + Fb)
        return dict(r=J * F, J=J, F=F, Fa=Fa, Fb=Fb, U0t=U0t, V=V, V0=V0, Wit_on=Wit_on, Wit_off=Wit_off,
                    eoff=math.exp(lam * self.off))

    def best(self, eps, s=0.0, lams=None):
        best = (math.inf, None, None)
        for lam in (self.LAMS if lams is None else lams):
            p = self.parts(eps, float(lam), s)
            if p is not None and p["r"] < best[0]:
                best = (p["r"], float(lam), p)
        return best

    def eps0(self, target=0.9, lo=1e-6, hi=2e-4, it=24):
        for _ in range(it):
            mid = math.sqrt(lo * hi)
            if self.best(mid)[0] <= target:
                lo = mid
            else:
                hi = mid
        return lo

    def t2rate(self, eps, target=0.9, it=12):
        b0 = self.best(eps)
        if b0[0] > target:
            return 0.0, b0
        lo, hi, bb = 0.0, 0.02, b0
        lam0 = b0[1]
        lams = np.geomspace(lam0 / 3, lam0 * 3, 21)
        for _ in range(it):
            mid = (lo + hi) / 2
            b = self.best(eps, mid, lams)
            if b[0] <= target:
                lo, bb = mid, b
            else:
                hi = mid
        return lo, bb

    def t1lim(self, target=0.9):
        lo, hi = 1e-7, 1e-2
        for _ in range(60):
            mid = math.sqrt(lo * hi)
            U0 = mid * self.T0
            if U0 < 1 and mid * self.T1 * (mid * self.T0 + U0 / (1 - U0)) <= target:
                lo = mid
            else:
                hi = mid
        return lo

    def t1rate(self, eps, target=0.9):
        def V1(s):
            U0 = eps * float(np.sum(np.exp(s * self.y0)))
            if U0 >= 1:
                return math.inf
            return eps * float(np.sum(np.exp(s * self.y1))) * (eps * self.T0 + U0 / (1 - U0))
        if V1(0.0) > target:
            return 0.0
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = (lo + hi) / 2
            if V1(mid) <= target:
                lo = mid
            else:
                hi = mid
        return lo


if __name__ == "__main__":
    import json, time
    D, a0, a1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    model = sys.argv[4] if len(sys.argv) > 4 else "willow"
    q = norm3d.WILLOW_T10_Q if model == "willow" else norm3d.EIGHT_45_Q
    nm = norm3d.Norm(norm3d.edges_from_q(q))
    t0 = time.time()
    E = Engine(nm, D, a0, a1)
    e0 = E.eps0()
    b = E.best(e0)
    out = dict(model=model, D=D, a0=a0, a1=a1, T0=E.T0, T1=E.T1, nu=E.nu, off=E.off, eps0_T2=e0, eps0_T1=E.t1lim(),
               lam=b[1], parts={k: float(v) for k, v in b[2].items()})
    rates = {}
    for f in (0.5, 0.7, 0.85):
        eps = f * e0
        s2, bb = E.t2rate(eps)
        rates["%.2f" % f] = dict(eps=eps, s2=s2, s1=E.t1rate(eps), lam=bb[1], r=bb[0])
    out["rates"] = rates
    out["sec"] = time.time() - t0
    print(json.dumps(out), flush=True)
