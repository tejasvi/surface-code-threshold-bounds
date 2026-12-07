"""developer 5 T2 bound with EXACT link-displacement tilts: in the route tilt exp(lam kappa N(R)), R = (sum of link steps) +
(in-cluster steps), use N(R) <= N(sum of links) + sum N(in-cluster steps); the t-fold link sum is counted exactly:
  E_t(lam) = sum_{v_1..v_t in S1} exp(lam kappa N(v_1 + ... + v_t))   (t <= tmax; FFT convolution powers, binned
  upward in N for a rigorous upper bound), and T1t(lam)^t for t > tmax.
Family weight: F = e^{lam off} eps [Wit_on S_on + Lnd_m eps T1 Wit_off/(1-V0) S_on] with
  S_on = sum_t (t+1) eps^t Lnd^t E_t  (case alpha and beta use the same link sums; beta's marked cluster: Lnd_m Lnd^{t}... see
  below), replacing (1-V)^{-2} = sum_t (t+1) V^t."""
import math, sys
import numpy as np
from numpy.fft import rfftn, irfftn
sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import norm3d
import t2final


class LinkSums:
    def __init__(self, nm, D, A1, tmax, kappa=1.05, binw=0.05):
        G = 2 * tmax * A1 + 2
        rr = np.arange(G)
        rr = np.where(rr > G // 2, rr - G, rr)
        g = np.meshgrid(rr, rr, rr, indexing="ij", sparse=True)
        linf = np.maximum(np.maximum(abs(g[0]), abs(g[1])), abs(g[2]))
        s1 = ((linf >= D) & (linf <= A1)).astype(np.float64)
        del linf
        # norm on the grid, computed in slabs to save memory
        Nb = np.empty((G, G, G), np.float32)
        for i in range(G):
            Z = np.stack(np.broadcast_arrays(np.full((G, G), rr[i]), rr[:, None], rr[None, :]), -1)
            Nb[i] = nm.Nb(Z)
        self.binw = binw
        nb = int(np.ceil(float(Nb.max()) / binw)) + 2
        bins = np.minimum((Nb / binw).astype(np.int64), nb - 1)     # floor; upper edge (b+1)*binw >= N
        F1 = rfftn(s1, axes=(0, 1, 2))
        del s1
        P = np.ones_like(F1)
        self.H = []
        for t in range(1, tmax + 1):
            P *= F1
            f = irfftn(P, s=(G, G, G), axes=(0, 1, 2))
            f = np.maximum(f, 0.0)
            self.H.append(np.bincount(bins.ravel(), weights=f.ravel(), minlength=nb))
            del f
        self.kappa = kappa
        self.tmax = tmax
        self.up = (np.arange(nb) + 1) * binw

    def E(self, lam):
        w = np.exp(lam * self.kappa * self.up)
        return [float(np.dot(h, w)) for h in self.H]


class Engine(t2final.Engine):
    def __init__(self, nm, D, a0, a1, tmax=8, **kw):
        super().__init__(nm, D, a0, a1, **kw)
        self.links = LinkSums(nm, D, self.A1, tmax, kappa=self.kappa)
        self.Ecache = {}

    def Et(self, lam):
        key = round(float(lam), 14)
        if key not in self.Ecache:
            self.Ecache[key] = self.links.E(lam)
        return self.Ecache[key]

    def parts(self, eps, lam, s=0.0):
        assert s == 0.0
        p = super().parts(eps, lam, 0.0)
        if p is None:
            return None
        T0 = self.T0
        U0t = p["U0t"]
        Lnd = eps * T0 + U0t / (1 - U0t)
        V = p["V"]
        E = self.Et(lam)
        tm = self.links.tmax
        S = 1.0 + sum((t + 1) * (eps * Lnd) ** t * E[t - 1] for t in range(1, tm + 1))
        S += sum((t + 1) * V ** t for t in range(tm + 1, tm + 4000))
        prod = 1 / (1 - V) ** 2
        # rescale F: F_alpha and F_beta both carry the route factor (1-V)^{-2}; replace it by S
        F = p["F"] * S / prod
        J = p["J"]
        q = dict(p)
        q.update(r=J * F, F=F, S_exact=S, S_prod=prod)
        return q


if __name__ == "__main__":
    import json, time
    D, a0, a1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tmax = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    nm = norm3d.Norm(norm3d.edges_from_q(norm3d.WILLOW_T10_Q))
    t0 = time.time()
    E = Engine(nm, D, a0, a1, tmax=tmax)
    t1 = time.time()
    e0 = E.eps0()
    b = E.best(e0)
    print(json.dumps(dict(D=D, a0=a0, a1=a1, tmax=tmax, eps0_T2=e0, lam=b[1], S_exact=b[2]["S_exact"],
                          S_prod=b[2]["S_prod"], V=b[2]["V"], setup=t1 - t0, sec=time.time() - t0)), flush=True)
