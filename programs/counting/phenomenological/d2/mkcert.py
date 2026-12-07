"""D2: make an integer potential certificate for the labelled-path rows.
usage: python mkcert.py PREFIX P_NUM P_DEN X_NUM X_DEN LAM_NUM LAM_DEN SCALE_BITS OUTPREFIX
Rows (one per state i):  sum_{(i -> j, label l)} w_l H_j  <=  lam H_i,   w_E = p X,  w_C = (1 - p) / X,
with p = P_NUM/P_DEN, X = X_NUM/X_DEN, lam = LAM_NUM/LAM_DEN.  H = ceil(v * 2^SCALE_BITS / max v) for the Perron
vector v of the weighted matrix (float), so every H_i is a positive integer <= 2^SCALE_BITS.
Writes OUTPREFIX.H (int64 little-endian, one per state) and OUTPREFIX.json (parameters, float Perron root, and a
float pre-check of the rows; the exact check is verify_rows)."""
import sys, json, math
import numpy as np
import scipy.sparse as sp

pre = sys.argv[1]
pn, pd, xn, xd, ln, ld = (int(z) for z in sys.argv[2:8])
bits = int(sys.argv[8])
outp = sys.argv[9]
p, X, lam = pn / pd, xn / xd, ln / ld
dt = np.dtype([("a", "<i4"), ("b", "<i4"), ("e", "u1")])
tr = np.fromfile(pre + ".trans", dtype=dt)
n = int(max(tr["a"].max(), tr["b"].max())) + 1
isE = tr["e"].astype(bool)
w = np.where(isE, p * X, (1 - p) / X)
A = sp.csr_matrix((w, (tr["a"], tr["b"])), shape=(n, n))
v = np.ones(n)
lamP = 0.0
for it in range(20000):
    u = A @ v
    m = u.max()
    ln_ = m / v.max()
    u /= m
    if it > 50 and abs(ln_ - lamP) < 1e-14 * ln_:
        v = u
        lamP = ln_
        break
    v, lamP = u, ln_
# states with no successors get v = 0 from the iteration; give them the smallest positive value (their rows are
# trivially satisfied: LHS = 0)
pos = v[v > 0]
vmin = pos.min() if len(pos) else 1.0
v = np.where(v > 0, v, vmin)
H = np.ceil(v / v.max() * float(2 ** bits)).astype(np.int64)
H = np.maximum(H, 1)
lhs = A @ H.astype(np.float64)
ratio = lhs / H
info = dict(prefix=pre, n=n, ntrans=int(len(tr)), p=[pn, pd], X=[xn, xd], lam=[ln, ld], scale_bits=bits,
            perron_float=float(lamP), float_max_row_ratio=float(ratio.max()), lam_float=lam,
            H_min=int(H.min()), H_max=int(H.max()), iterations=it,
            margin_ok_float=bool(ratio.max() <= lam))
H.tofile(outp + ".H")
json.dump(info, open(outp + ".json", "w"))
print(json.dumps(info), flush=True)
