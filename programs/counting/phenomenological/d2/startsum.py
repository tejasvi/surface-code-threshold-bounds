"""D2: exact start constant K0 = (w_E + w_C)^2 * sum_{states s} w(s) H(s) / H_min  (rational, then a float
upper bound), where w(s) = product of the label weights of the K edges of state s.
usage: python startsum.py PREFIX HFILE P_NUM P_DEN X_NUM X_DEN"""
import sys, json
from fractions import Fraction
import numpy as np

pre, hf = sys.argv[1], sys.argv[2]
pn, pd, xn, xd = (int(z) for z in sys.argv[3:7])
wE = Fraction(pn, pd) * Fraction(xn, xd)
wC = (1 - Fraction(pn, pd)) / Fraction(xn, xd)
H = np.fromfile(hf, dtype="<i8")
labs = [l.split()[1] for l in open(pre + ".states")]
K = len(labs[0])
# group by number of C labels: w(s) = wE^(K-c) wC^c
tot_by_c = [0] * (K + 1)
for i, lb in enumerate(labs):
    tot_by_c[lb.count("C")] += int(H[i])
S = sum(Fraction(t) * wE ** (K - c) * wC ** c for c, t in enumerate(tot_by_c))
K0 = (wE + wC) ** 2 * S / int(H.min())
print(json.dumps(dict(prefix=pre, K=K, wE=float(wE), wC=float(wC), K0_float_up=float(K0) * (1 + 1e-12),
                      K0_num_digits=len(str(K0.numerator)), H_min=int(H.min()))), flush=True)
