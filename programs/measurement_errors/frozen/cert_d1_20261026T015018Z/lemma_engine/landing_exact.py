"""Exact lattice sum J(lam) = sum_{D in Z^3} exp(-lam N(D)) for the polyhedral norm with unit ball conv{+-e_k/w_k}:
complete simplicial fan from the hull facets; inclusion-exclusion over relative interiors of 3D cones, 2D faces and
rays.  Checked against a direct sum at moderate lam."""
import itertools, sys
import numpy as np
from scipy.spatial import ConvexHull
sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import norm3d


def par_points(G, open_low):
    """lattice points sum t_j g_j with t in [0,1)^k (open_low=False) or (0,1]^k (open_low=True), G rows = generators."""
    k = len(G)
    lo = np.minimum(0, G).sum(axis=0)
    hi = np.maximum(0, G).sum(axis=0)
    pts = []
    Gt = G.T.astype(float)
    for p in itertools.product(*[range(lo[i], hi[i] + 1) for i in range(3)]):
        t, res, rk, sv = np.linalg.lstsq(Gt, np.array(p, float), rcond=None)
        if np.linalg.norm(Gt @ t - p) > 1e-9:
            continue
        if open_low:
            ok = np.all(t > 1e-9) and np.all(t <= 1 + 1e-9)
        else:
            ok = np.all(t >= -1e-9) and np.all(t < 1 - 1e-9)
        if ok:
            pts.append(p)
    return np.array(pts, float)


class ExactLanding:
    def __init__(self, nm):
        E = np.array([e for e, w in nm.edges], int)
        W = np.array([w for e, w in nm.edges], float)
        gens = np.vstack([E, -E])
        wts = np.concatenate([W, W])
        P = gens / wts[:, None]
        hull = ConvexHull(P)
        self.nm = nm
        self.c3 = []
        faces = {}
        rays = {}
        for simp in hull.simplices:
            G = gens[simp]
            th = np.linalg.solve(P[simp], np.ones(3))
            pts = par_points(G, open_low=True)          # relint of the closed cone: t in (0,1]
            self.c3.append((pts @ th, wts[simp]))
            for a, b in itertools.combinations(sorted(simp), 2):
                faces.setdefault((a, b), th)
            for a in simp:
                rays[a] = rays.get(a, 0) + 1
        self.c2 = []
        for (a, b), th in faces.items():
            G = gens[[a, b]]
            pts = par_points(G, open_low=True)
            self.c2.append((pts @ th, wts[[a, b]]))
        self.c1 = [(wts[a],) for a in rays]
        self.nfacets = len(hull.simplices)

    def full(self, lam):
        lam = float(lam)
        tot = 1.0
        for pth, w in self.c3:
            tot += np.sum(np.exp(-lam * pth)) / np.prod(1 - np.exp(-lam * w))
        for pth, w in self.c2:
            tot += np.sum(np.exp(-lam * pth)) / np.prod(1 - np.exp(-lam * w))
        for (w,) in self.c1:
            tot += np.exp(-lam * w) / (1 - np.exp(-lam * w))
        return tot


if __name__ == "__main__":
    nm = norm3d.Norm(norm3d.edges_from_q(norm3d.WILLOW_T10_Q))
    X = ExactLanding(nm)
    from t2new import Landing
    Lc = Landing(nm)
    r = np.arange(-150, 151)
    g = np.meshgrid(r, r, r, indexing="ij")
    Nb = nm.Nb(np.stack(g, -1))
    for lam in (0.3, 0.1, 0.05):
        print("lam %.3f exact %.6g direct %.6g closed-cone %.6g" % (lam, X.full(lam), np.sum(np.exp(-lam * Nb)), Lc.full(lam)))
    for lam in (0.02, 0.01, 0.005, 0.003):
        print("lam %.3f exact %.6g closed-cone %.6g ratio %.4f" % (lam, X.full(lam), Lc.full(lam), Lc.full(lam) / X.full(lam)))
