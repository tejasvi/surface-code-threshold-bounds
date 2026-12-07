"""startsum_aug.py (2026-10-26): start constant of an augmented (rotated-code) certificate of tm2d_aug.
K0_rot = 2 (w_E + w_C)^2 * sum over distinct K-step labelled walks sigma of w(sigma) * max_h H(sigma, h) / H_min,
where the max runs over the near states (sigma, h) and the bulk state sigma, and H_min is the least H over all states.
With d half-edges at b1 the bound is  P(fail) <= d * K0_rot * lam_p^(d - 2 - K) / (1 - lam_p)
(the factor 2 is the number of half-edges at a check of the far rough side). Exact rational arithmetic.
usage: python startsum_aug.py PREFIX P_NUM P_DEN X_NUM X_DEN
"""
import sys, json
from fractions import Fraction
import numpy as np

pre = sys.argv[1]
pn, pd, xn, xd = (int(z) for z in sys.argv[2:6])
wE = Fraction(pn, pd) * Fraction(xn, xd)
wC = (1 - Fraction(pn, pd)) / Fraction(xn, xd)
near = [l.split() for l in open(pre + ".near_states")]
bulk = [l.split() for l in open(pre + ".bulk_states")]
H = np.fromfile(pre + ".aug_H", dtype="<i8")
nn, nb = len(near), len(bulk)
assert len(H) == nn + 2 * nb
best = {}
for i, (s, l, h) in enumerate(near):
    k = (s, l)
    best[k] = max(best.get(k, 0), int(H[i]))
for i, (s, l) in enumerate(bulk):
    k = (s, l)
    best[k] = max(best.get(k, 0), int(H[nn + nb + i]))
Hmin = int(H.min())
K = len(near[0][1])
tot_by_c = [0] * (K + 1)
for (s, l), hv in best.items():
    tot_by_c[l.count("C")] += hv
S = sum(Fraction(t) * wE ** (K - c) * wC ** c for c, t in enumerate(tot_by_c))
K0 = 2 * (wE + wC) ** 2 * S / Hmin
print(json.dumps(dict(prefix=pre, K=K, near_states=nn, bulk_states=nb, distinct_walks=len(best), H_min=Hmin,
                      wE=float(wE), wC=float(wC), K0_rot_float_up=float(K0) * (1 + 1e-12))), flush=True)
