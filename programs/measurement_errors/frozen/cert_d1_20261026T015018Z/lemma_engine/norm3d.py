"""Polyhedral metric norm of a translation-invariant weighted lattice graph (one vertex class), on block displacements.

N(z) = min { sum_k w_k |n_k| : sum_k n_k e_k = z, n real }  (edges usable both ways)
     = max { theta . z : |theta . e_k| <= w_k for all k }   (LP duality)
For every path from x to y in the graph: weight >= N(y - x) (each edge e: w_e >= |theta . e| >= theta . e).
We enumerate the vertices of the dual polytope P* = {theta : |theta.e_k| <= w_k}; N(z) = max over vertices of theta.z.
Coordinates: (t, X, Y) detector units; block displacement (dt, dX, dY) in blocks of L x L x Lt maps to
(Lt dt, L dX, L dY); with Lt = ell L the block norm is Nb(D) = N(ell dt, dX, dY) (per unit L)."""
import itertools
import numpy as np
from scipy.optimize import linprog

WILLOW_T10 = [((0, 1, -1), 4.717), ((0, 1, 1), 4.078), ((1, 0, 0), 4.175), ((1, 1, -1), 5.207), ((1, 1, 1), 5.969),
              ((1, 2, 0), 5.969)]


def edges_from_q(qtab):
    """qtab: list of ((dt,dX,dY), q); weight log((1-q)/q)."""
    return [(off, float(np.log((1 - q) / q))) for off, q in qtab]


WILLOW_T10_Q = [((0, 1, -1), 8.8600e-03), ((0, 1, 1), 1.6653e-02), ((1, 0, 0), 1.5143e-02), ((1, 1, -1), 5.4500e-03),
                ((1, 1, 1), 2.5500e-03), ((1, 2, 0), 2.5500e-03)]
EIGHT_45_Q = [((0, 1, -1), 2.1600e-02), ((0, 1, 1), 1.4400e-02), ((1, -1, -1), 4.8000e-03), ((1, -1, 1), 2.4000e-03),
              ((1, -2, 0), 2.4000e-03), ((1, 0, 0), 1.9800e-02)]


def dual_vertices(edges):
    E = np.array([e for e, w in edges], float)
    W = np.array([w for e, w in edges], float)
    A = np.vstack([E, -E])
    b = np.concatenate([W, W])
    verts = []
    for i, j, k in itertools.combinations(range(len(A)), 3):
        M = A[[i, j, k]]
        if abs(np.linalg.det(M)) < 1e-12:
            continue
        th = np.linalg.solve(M, b[[i, j, k]])
        if np.all(A @ th <= b + 1e-9):
            if not any(np.allclose(th, v, atol=1e-9) for v in verts):
                verts.append(th)
    return np.array(verts)


class Norm:
    def __init__(self, edges, ell=1.0):
        self.edges = edges
        self.V = dual_vertices(edges)
        self.ell = ell

    def N(self, Z):
        """Z: (..., 3) array of (t, X, Y) displacements in lattice units."""
        return np.max(np.asarray(Z, float) @ self.V.T, axis=-1)

    def Nb(self, D):
        """block displacement (dt, dX, dY) -> norm per unit L."""
        D = np.asarray(D, float)
        Z = D * np.array([self.ell, 1.0, 1.0])
        return self.N(Z)

    def lp_check(self, z):
        E = np.array([e for e, w in self.edges], float).T
        W = np.array([w for e, w in self.edges], float)
        c = np.concatenate([W, W])
        res = linprog(c, A_eq=np.hstack([E, -E]), b_eq=np.asarray(z, float), bounds=(0, None), method="highs")
        return res.fun


if __name__ == "__main__":
    for name, q in (("willow t=1.0", WILLOW_T10_Q), ("8-step 4.5e-3", EIGHT_45_Q)):
        nm = Norm(edges_from_q(q))
        print(name, "edges:", [(e, round(w, 3)) for e, w in nm.edges])
        print("  dual vertices:", len(nm.V))
        rng = np.random.default_rng(1)
        err = 0
        for _ in range(300):
            z = rng.integers(-20, 21, 3)
            err = max(err, abs(nm.N(z) - nm.lp_check(z)))
        print("  max |N - LP| over 300 random z:", err)
        corners = np.array(list(itertools.product((-1, 1), repeat=3)))
        print("  N at cube corners (t,X,Y):", {tuple(c): round(float(nm.N(c)), 3) for c in corners})
        axes = np.eye(3)
        print("  N axes:", [round(float(nm.N(a)), 3) for a in axes], " N(0,1,1)", round(float(nm.N([0, 1, 1])), 3))
        # min of N over the l_inf unit sphere (attained at a vertex of the cube surface arrangement; sample finely)
        g = np.linspace(-1, 1, 81)
        P = np.array(np.meshgrid(g, g, g, indexing="ij")).reshape(3, -1).T
        P = P[np.max(abs(P), axis=1) == 1]
        n = nm.N(P)
        print("  min/max N on l_inf sphere:", round(float(n.min()), 3), round(float(n.max()), 3))
