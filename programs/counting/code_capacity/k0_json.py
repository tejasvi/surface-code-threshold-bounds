"""k0_json.py (2026-10-26): exact start constant from the JSON of tm2d_aug_omp (rotated) or tm2d_seam (torus).
tot_by_c[c] = sum over the distinct K-step labelled walks sigma with c C-labels of max H over the copies of sigma (near
heights or seam offsets, and the bulk state); H_min = least H over all states. S = sum_c tot_by_c[c] wE^(K-c) wC^c with
wE = pX, wC = (1-p)/X.
  mode rot (tm2d_aug_omp): K0_rot = 2 (wE + wC)^2 S / H_min, used as P <= d K0_rot lam^(d-2-K)/(1-lam);
  mode tor (tm2d_seam):    K0_tor = S / H_min (no half-edges), used as P <= L^2 K0_tor lam^(L-K)/(1-lam).
Exact rational arithmetic; the float printed is rounded up by a relative 1e-12.
usage: python k0_json.py FILE.json MODE P_NUM P_DEN X_NUM X_DEN
"""
import sys, json
from fractions import Fraction

d = json.load(open(sys.argv[1]))
mode = sys.argv[2]
assert mode in ("rot", "tor")
pn, pd, xn, xd = (int(z) for z in sys.argv[3:7])
p, X = Fraction(pn, pd), Fraction(xn, xd)
wE, wC = p * X, (1 - p) / X
K = int(d["M"]) - 1
tot = [int(t) for t in d["tot_by_c"]]
assert len(tot) == K + 1
S = sum(Fraction(t) * wE ** (K - c) * wC ** c for c, t in enumerate(tot))
K0 = (2 * (wE + wC) ** 2 if mode == "rot" else 1) * S / int(d["H_min"])
print(json.dumps(dict(file=sys.argv[1], mode=mode, K=K, H_min=int(d["H_min"]), K0_float_up=float(K0) * (1 + 1e-12),
                      K0_numerator_digits=len(str(K0.numerator)))), flush=True)
