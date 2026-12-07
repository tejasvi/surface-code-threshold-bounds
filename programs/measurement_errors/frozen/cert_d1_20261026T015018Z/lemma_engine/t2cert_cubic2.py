"""developer 2: explicit T1/T2 bounds (Lemma T2* + end lemma E, developer 5's t2cert.py logic, unchanged formulas) for the
phenomenological decoding graph: cubic lattice, unit steps, uniform weights, isotropic blocks L x L x L.
Metric facts for this graph (replacing developer 5's measured Willow inputs, F1 of the reviewer's Part 2):
  every edge has weight 1 = N(delta_e) with N = l1 norm; d(x, y) = |x - y|_1 exactly for all detectors of the box
  (monotone paths stay in the box), so c0' = 0; uniform decoder weights (PyMatching integer weights all equal), so
  kappa = 1; half-edges (weight 1) only on the rough Y sides; NY = Nb(0,0,1) = 1, nu = 3.
Block norm per unit L: Nb(D) = |D|_1.  The /L terms of c_ends use the half-edge weight 1 and one parity step 1.
usage: python t2cert_cubic2.py D a0 a1 eps L kappa NMAX NLAM NBIS
(variant of t2cert_cubic.py for the slower D = 5 grids: no eps0 bisection, witness depth NMAX (the engine's tail
term bounds deeper witnesses, so a smaller NMAX gives a valid, slightly weaker bound), NLAM lambda points around the
s = 0 optimum, NBIS bisection steps for s2)"""
import itertools, math, sys
import numpy as np
sys.dont_write_bytecode = True
sys.path.insert(0, "work/measurement_errors/lemma_engine")
import norm3d, t2final
from t2aniso import AnisoNorm
import t2cert                                     # TiltLanding (unchanged)

D, a0, a1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
eps, L = float(sys.argv[4]), int(sys.argv[5])
kappa = float(sys.argv[6])
NMAX, NLAM, NBIS = int(sys.argv[7]), int(sys.argv[8]), int(sys.argv[9])
C0P = 0.0
W_HALF, W_PAR = 1.0, 1.0
nm = AnisoNorm([((1, 0, 0), 1.0), ((0, 1, 0), 1.0), ((0, 0, 1), 1.0)], (1.0, 1.0, 1.0))
NY = float(nm.Nb(np.array([0.0, 0.0, 1.0])))


class E(t2final.Engine):
    def __init__(self):
        super().__init__(nm, D, a0, a1, kappa=kappa, nmax=NMAX)
        self.land = t2cert.TiltLanding(nm)
        self.off = (1 + self.kappa) * D * self.nu + self.kappa * C0P / L


E = E()
E.LAMS = np.geomspace(2e-3, 2.0, 96)
h_s = a1 // 2 + 1
A1 = D - 1 + a1
H0 = 2 * h_s + A1 + 1
c_ends = D * E.nu + E.kappa * (D * E.nu + C0P / L) + E.kappa * (E.nu + C0P / L) \
    + E.kappa * (2 * h_s + A1) * NY + 2 * E.kappa * (W_HALF + W_PAR) / L
print(f"cubic phenomenological graph; D={D} a0={a0} a1={a1} L={L} kappa={kappa}; nu={E.nu:.3f} NY={NY:.3f} "
      f"off={E.off:.2f} c_ends={c_ends:.2f} h_s={h_s} H0={H0} T0={E.T0} T1={E.T1}", flush=True)
print(f"NMAX={NMAX} NLAM={NLAM} NBIS={NBIS}; T1 limit {E.t1lim():.4e}", flush=True)
E.LAMS = np.geomspace(2e-3, 0.5, 24)
b0 = E.best(eps)
if b0[0] > 0.9:
    print(f"eps={eps:.3e}: r(0) = {b0[0]:.3f} > 0.9: NOT CONVERGENT", flush=True)
    sys.exit(1)
lams = np.geomspace(b0[1] / 2, b0[1] * 6, NLAM)
lo, hi, bb, sb = 0.0, 0.05, b0, 0.0
for _ in range(NBIS):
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
E_top = eps * Wt * (1 + eps * T1t * Wt) / (1 - V)
r = p["r"]
C2 = 4 * (h_s + 1) * G_bot * Jv * E_top * math.exp(lam2 * c_ends) / (1 - r)
s1 = E.t1rate(eps)
U0s = eps * float(np.sum(np.exp(s1 * E.y0)))
T1s = float(np.sum(np.exp(s1 * E.y1)))
W1 = 1 / (1 - U0s)
V1 = eps * T1s * (eps * E.T0 + U0s / (1 - U0s))
C1 = (h_s + 1) * W1 * (1 + eps * T1s * W1) / (1 - V1)
print(f"eps={eps:.3e}: r(0) = {b0[0]:.4f}; T2 rate s2={s2:.5f} at lam={lam2:.5f} (r={r:.3f}, V={V:.4f}, J={Jv:.3e}, "
      f"e^(lam c_ends)={math.exp(lam2 * c_ends):.3f})", flush=True)
print(f"   P(T2) <= {C2:.4e} n_x n_t exp(-{s2:.5f} (n_y - {H0}))", flush=True)
print(f"   P(T1) <= {C1:.4e} n_x n_t exp(-{s1:.5f} (n_y - {H0}))   [V1(s1)={V1:.3f}]", flush=True)
for target in (1e-1, 1e-3):
    for n in range(50, 10 ** 7, 10):
        if (C2 * n * n * math.exp(-s2 * (n - H0)) + C1 * n * n * math.exp(-s1 * (n - H0))) < target:
            print(f"   cube code n_x = n_y = n_t = n blocks: bound < {target:g} from n = {n} (d ~ {n * L})", flush=True)
            break
