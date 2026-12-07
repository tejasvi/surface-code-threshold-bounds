"""Exact link-displacement sums with signed height tilt:
   E_t(lam, s) = sum_{v_1..v_t in S1} exp(lam kappa Nb(v_1+...+v_t) + s (v_1+...+v_t)_Y),
joint histogram over (Nb bin, Y) of the t-fold convolution powers (Nb binned upward: rigorous upper bound)."""
import math, sys
import numpy as np
from numpy.fft import rfftn, irfftn
sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import t2final


class LinkSums2:
    def __init__(self, nm, D, A1, tmax, kappa=1.05, binw=0.1):
        G = 2 * tmax * A1 + 2
        rr = np.arange(G)
        rr = np.where(rr > G // 2, rr - G, rr)
        g = np.meshgrid(rr, rr, rr, indexing="ij", sparse=True)
        linf = np.maximum(np.maximum(abs(g[0]), abs(g[1])), abs(g[2]))
        s1 = ((linf >= D) & (linf <= A1)).astype(np.float64)
        del linf
        Nb = np.empty((G, G, G), np.float32)
        for i in range(G):
            Z = np.stack(np.broadcast_arrays(np.full((G, G), rr[i]), rr[:, None], rr[None, :]), -1)
            Nb[i] = nm.Nb(Z)
        nb = int(np.ceil(float(Nb.max()) / binw)) + 2
        bins = np.minimum((Nb / binw).astype(np.int64), nb - 1)
        del Nb
        yidx = np.broadcast_to((rr + G // 2)[None, None, :], (G, G, G))   # Y = third coordinate
        joint = (bins * G + yidx).ravel()
        del bins
        F1 = rfftn(s1, axes=(0, 1, 2))
        del s1
        P = np.ones_like(F1)
        self.H = []
        for t in range(1, tmax + 1):
            P *= F1
            f = np.maximum(irfftn(P, s=(G, G, G), axes=(0, 1, 2)), 0.0)
            self.H.append(np.bincount(joint, weights=f.ravel(), minlength=nb * G).reshape(nb, G))
            del f
        self.kappa, self.tmax, self.G = kappa, tmax, G
        self.up = (np.arange(nb) + 1) * binw
        self.yv = (np.arange(G) - G // 2).astype(float)

    def E(self, lam, s=0.0):
        wN = np.exp(lam * self.kappa * self.up)
        wY = np.exp(s * self.yv)
        return [float(wN @ h @ wY) for h in self.H]


class Engine(t2final.Engine):
    def __init__(self, nm, D, a0, a1, tmax=8, **kw):
        super().__init__(nm, D, a0, a1, **kw)
        self.links = LinkSums2(nm, D, self.A1, tmax, kappa=self.kappa)
        self.Ecache = {}

    def parts(self, eps, lam, s=0.0):
        p = super().parts(eps, lam, s)
        if p is None:
            return None
        U0t, V = p["U0t"], p["V"]
        Lnd = eps * self.T0 + U0t / (1 - U0t)
        key = (round(float(lam), 14), round(float(s), 14))
        if key not in self.Ecache:
            self.Ecache[key] = self.links.E(lam, s)
        E = self.Ecache[key]
        tm = self.links.tmax
        S = 1.0 + sum((t + 1) * (eps * Lnd) ** t * E[t - 1] for t in range(1, tm + 1))
        S += sum((t + 1) * V ** t for t in range(tm + 1, tm + 4000))
        prod = 1 / (1 - V) ** 2
        q = dict(p)
        q.update(r=p["J"] * p["F"] * S / prod, F=p["F"] * S / prod, S_exact=S, S_prod=prod)
        return q
