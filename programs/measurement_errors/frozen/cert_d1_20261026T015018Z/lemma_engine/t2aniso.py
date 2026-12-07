"""LEMMA T2* for anisotropic blocks: block sizes (Lt, Lx, Ly) in (t, X, Y) detector units, block norm
   Nb(D) = N(Lt D_t, Lx D_X, Ly D_Y) / Lref   (Lref = Ly; only the shape of the unit ball relative to the l_inf block
   lattice matters).  Units S0, S1, cutoffs and independence distance D are in block units on every axis (D = 4 when
   Lx >= 2Rx+2, Ly >= 2Ry+2, Lt >= 2Rt+1).
Landing sum: for every lattice point D and x in the unit cube around it, Nb(x) <= Nb(D) + nu/2, hence
   sum_{Z^3} e^{-lam Nb} <= e^{lam nu/2} int e^{-lam Nb(x)} dx = e^{lam nu/2} 6 vol(B_Nb)/lam^3, and
   J = sum_{|D| >= Sw1} <= e^{lam nu/2} 6 vol(B_Nb)/lam^3 - sum_{|D| < Sw1} e^{-lam Nb(D)}   (rigorous upper bound;
   vol(B_Nb) = vol(conv{+-e_k/w_k}) Lref^3/(Lt Lx Ly)).  Height tilt s: only s = 0 here (eps0).
usage: python t2aniso.py D a0 a1 sx [st sy] [link]   (scales relative to Ly; 'link' = exact link-sum refinement)"""
import itertools, math, sys
import numpy as np
from scipy.spatial import ConvexHull
sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import norm3d
import t2final
import t2link


class AnisoNorm(norm3d.Norm):
    def __init__(self, edges, scale):
        super().__init__(edges, ell=1.0)
        self.scale = np.asarray(scale, float)          # (st, sx, sy) = (Lt, Lx, Ly)/Lref
        E = np.array([e for e, w in edges], float)
        W = np.array([w for e, w in edges], float)
        P = np.vstack([E / W[:, None], -E / W[:, None]])
        self.volN = ConvexHull(P).volume                # vol of the unit ball of N in lattice units
        self.volNb = self.volN / float(np.prod(self.scale))

    def Nb(self, D):
        return self.N(np.asarray(D, float) * self.scale)


class IntLanding:
    def __init__(self, nm):
        self.nm = nm
        corners = np.array(list(itertools.product((-1, 1), repeat=3)), float)
        self.nu = float(np.max(nm.Nb(corners)))
        self.volNb = nm.volNb

    def full(self, lam, s=0.0):
        assert s == 0.0
        return math.exp(lam * self.nu / 2) * 6.0 * self.volNb / lam ** 3


def make_engine(base, nm, D, a0, a1, **kw):
    class E(base):
        def __init__(self):
            super().__init__(nm, D, a0, a1, **kw)
            self.land = IntLanding(nm)
    return E()


if __name__ == "__main__":
    import json, time
    D, a0, a1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    sx = float(sys.argv[4]) if len(sys.argv) > 4 else 1.0
    st = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
    sy = float(sys.argv[6]) if len(sys.argv) > 6 else 1.0
    link = len(sys.argv) > 7 and sys.argv[7] == "link"
    nm = AnisoNorm(norm3d.edges_from_q(norm3d.WILLOW_T10_Q), (st, sx, sy))
    t0 = time.time()
    if link:
        E = make_engine(t2link.Engine, nm, D, a0, a1, tmax=8)
    else:
        E = make_engine(t2final.Engine, nm, D, a0, a1)
    e0 = E.eps0()
    b = E.best(e0)
    corners = np.array(list(itertools.product((-1, 1), repeat=3)), float)
    g = np.linspace(-1, 1, 41)
    Pp = np.array(np.meshgrid(g, g, g, indexing="ij")).reshape(3, -1).T
    Pp = Pp[np.max(abs(Pp), axis=1) == 1]
    nbs = nm.Nb(Pp)
    print(json.dumps(dict(D=D, a0=a0, a1=a1, scale=[st, sx, sy], link=link, nu=E.nu, off=E.off, volNb=nm.volNb,
                          Nb_sphere_min=float(nbs.min()), Nb_sphere_max=float(nbs.max()),
                          axes=[float(nm.Nb(v)) for v in np.eye(3)], eps0_T2=e0, eps0_T1=E.t1lim(), lam=b[1],
                          V=b[2]["V"], J=b[2]["J"], F=b[2]["F"], sec=time.time() - t0)), flush=True)
