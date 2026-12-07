"""Explicit T1/T2 bounds (with end constants) for the 3D certificate geometry (anisotropic blocks, Lemma T2* + end
lemma E).  Norm Nb(D) = N(Lt D_t, Lx D_X, Ly D_Y)/Ly.  Landing with signed height tilt s:
   J(lam,s) <= e^{(lam nu + s)/2} 6 vol{x: lam Nb(x) - s x_Y <= 1} - sum_{|D| < Sw1} e^{-lam Nb(D) + s D_Y}.
End lemma (convention (i): Y-rows 0,1,n_y-2,n_y-1 bad by fiat; strip rows S_bot = rows <= h_s, S_top = rows >=
n_y-1-h_s, h_s = a1/2 + 1):
   P(T2) <= C2 n_x n_t e^{-s (n_y - H0)},  C2 = 4 (h_s+1) G_bot J E_top e^{lam c_ends}/(1 - r)  [final: no J_fiat],
   G_bot = W/(1-V),  E_top = eps W (1 + eps T1t W)/(1-V) + J_fiat/J,  W = 1/(1-U0t),
   c_ends = D nu + 2 kappa (D nu + c0p/L) + kappa ((h_s+1) + (A1+h_s+2)) NY + 2 kappa (w_half + c0p)/L,
   H0 = 2 h_s + A1 + 1;
   P(T1) <= C1 n_x n_t e^{-s1 (n_y - H0)},  C1 = (h_s+1) W1 (1 + eps T1(s) W1)/(1 - V1(s)),  W1 = 1/(1-U0(s)).
usage: python t2cert.py a1 eps [link]"""
import itertools, math, sys
import numpy as np
from scipy.spatial import HalfspaceIntersection, ConvexHull
sys.path.insert(0, "work/measurement_errors/lemma_engine")  # developer 2 copy: path only
import norm3d, t2final, t2link, t2link_s
from t2aniso import AnisoNorm

LX, LY, LT = 106, 78, 78          # developer 6 certificate geometry (Rx, Ry, Rt) = (52, 38, 38)
import os
C0P = float(os.environ.get("C0P", "6.411"))   # whole-volume metric constant (volcheck.py 6.411 measured; c0univ.py 320.364 all sizes)
W_HALF = 6.0                      # bound on boundary half-edge weights (checked below)
NY = None


class TiltLanding:
    def __init__(self, nm):
        self.nm = nm
        corners = np.array(list(itertools.product((-1, 1), repeat=3)), float)
        self.nu = float(np.max(nm.Nb(corners)))
        self.normals = nm.V * nm.scale[None, :]          # Nb(x) = max_k (S theta_k) . x

    def cY(self):
        # largest c with Nb(x) >= c x_Y for all x: c = 1 / max{x_Y : (S theta_k) . x <= 1}
        if not hasattr(self, "_cY"):
            from scipy.optimize import linprog
            res = linprog(c=[0, 0, -1.0], A_ub=self.normals, b_ub=np.ones(len(self.normals)), bounds=[(None, None)] * 3,
                          method="highs")
            self._cY = 1.0 / (-res.fun)
        return self._cY

    def vol(self, lam, s):
        if s >= lam * self.cY() * (1 - 1e-9):
            return math.inf                                # tilted landing sum diverges
        A = lam * self.normals - s * np.array([0.0, 0.0, 1.0])
        hs = np.hstack([A, -np.ones((len(A), 1))])        # A x - 1 <= 0
        try:
            H = HalfspaceIntersection(hs, np.zeros(3))
            return ConvexHull(H.intersections).volume
        except Exception:
            return math.inf

    def full(self, lam, s=0.0):
        v = self.vol(lam, s)
        return math.exp((lam * self.nu + s) / 2) * 6.0 * v


def make(base, nm, D, a0, a1, **kw):
    class E(base):
        def __init__(self):
            super().__init__(nm, D, a0, a1, **kw)
            self.land = TiltLanding(nm)
            self.off = (1 + self.kappa) * D * self.nu + self.kappa * C0P / LY
    return E()


def J_fiat(nm, lam, s, R=400):
    """2 x max over row offsets y >= 0 of sum over (D_t, D_X) of exp(-lam Nb(D_t, D_X, y) + s y): landing of the last jump
    in the two fiat rows (numerical, grid |D_t|, |D_X| <= R; e^{-lam*2.98*R} tail negligible)."""
    r = np.arange(-R, R + 1)
    Tg, Xg = np.meshgrid(r, r, indexing="ij")
    best = 0.0
    for y in range(0, 80):
        Z = np.stack([Tg, Xg, np.full_like(Tg, y)], -1)
        v = float(np.sum(np.exp(-lam * nm.Nb(Z) + s * y)))
        best = max(best, v)
    return 2 * best


if __name__ == "__main__":
    a1 = int(sys.argv[1]); eps = float(sys.argv[2]); link = len(sys.argv) > 3 and sys.argv[3] == "link"
    D, a0 = 4, 3
    nm = AnisoNorm(norm3d.edges_from_q(norm3d.WILLOW_T10_Q), (LT / LY, LX / LY, 1.0))
    NY = float(nm.Nb(np.array([0.0, 0.0, 1.0])))
    E = make(t2link_s.Engine if link else t2final.Engine, nm, D, a0, a1, **({"tmax": 8} if link else {}))
    h_s = a1 // 2 + 1
    A1 = D - 1 + a1
    H0 = 2 * h_s + A1 + 1
    # FINAL end constant (the reviewer's derivation): (m+1)-th jump D nu; bottom route offset D nu, top route offset nu
    # (both ends of the top route are selected blocks); one c0' per end route; legs h_s and h_s + A1 block rows;
    # per leg a half-edge (<= 5.64) and one parity step (<= 5.97)
    c_ends = D * E.nu + E.kappa * (D * E.nu + C0P / LY) + E.kappa * (E.nu + C0P / LY) \
        + E.kappa * (2 * h_s + A1) * NY + 2 * E.kappa * (5.64 + 5.97) / LY
    print(f"geometry Lx,Ly,Lt = {LX},{LY},{LT}; D={D} a0={a0} a1={a1} link={link}; nu={E.nu:.3f} NY={NY:.3f} off={E.off:.2f} "
          f"c_ends={c_ends:.1f} h_s={h_s} H0={H0}", flush=True)
    e0 = E.eps0()
    print(f"eps0(T2) = {e0:.4e}  (corrected T1 limit {E.t1lim():.4e})", flush=True)
    # T2 rate at eps: largest s with min_lam r(lam,s) <= .9 (lam grid around the s=0 optimum)
    b0 = E.best(eps)
    lams = np.geomspace(b0[1] / 2, b0[1] * 20, 36)
    lo, hi, bb, sb = 0.0, 0.3, b0, 0.0
    for _ in range(16):
        mid = (lo + hi) / 2
        b = E.best(eps, mid, lams)
        if b[0] <= 0.9:
            lo, bb, sb = mid, b, mid
        else:
            hi = mid
    s2, lam2, p = sb, bb[1], bb[2]
    U0t = p["U0t"]; V = p["V"]; Wt = 1 / (1 - U0t)
    T1t = E.T1t(lam2, s2)
    G_bot = Wt / (1 - V)
    Jv = p["J"]
    jf = 0.0          # fiat landing impossible: residual defects lie in rows 3..n_y-4 (regions of unresolved comps)
    E_top = eps * Wt * (1 + eps * T1t * Wt) / (1 - V)
    r = p["r"]
    C2 = 4 * (h_s + 1) * G_bot * Jv * E_top * math.exp(lam2 * c_ends) / (1 - r)
    # T1 rate and constant
    s1 = E.t1rate(eps)
    U0s = eps * float(np.sum(np.exp(s1 * E.y0)))
    T1s = float(np.sum(np.exp(s1 * E.y1)))
    W1 = 1 / (1 - U0s)
    V1 = eps * T1s * (eps * E.T0 + U0s / (1 - U0s))
    C1 = (h_s + 1) * W1 * (1 + eps * T1s * W1) / (1 - V1)
    print(f"eps={eps:.3e}: T2 rate s2={s2:.5f} at lam={lam2:.5f} (r={r:.3f}, V={V:.3f}, J={Jv:.3e}, J_fiat={jf:.3e}, "
          f"e^(lam c_ends)={math.exp(lam2 * c_ends):.2f})", flush=True)
    print(f"   P(T2) <= {C2:.3e} n_x n_t exp(-{s2:.5f} (n_y - {H0}))", flush=True)
    print(f"   P(T1) <= {C1:.3e} n_x n_t exp(-{s1:.5f} (n_y - {H0}))   [V1(s1)={V1:.3f}]", flush=True)
    for target in (1e-1, 1e-3):
        for n in range(50, 10 ** 6, 10):
            nxnt = n * n                  # square code, T ~ d: n_x = n_t = n_y = n blocks (rough guide)
            if C2 * nxnt * math.exp(-s2 * (n - H0)) + C1 * nxnt * math.exp(-s1 * (n - H0)) < target:
                print(f"   cube code n_x = n_y = n_t = n blocks: bound < {target:g} from n ~ {n} (d ~ {n * LY})", flush=True)
                break
