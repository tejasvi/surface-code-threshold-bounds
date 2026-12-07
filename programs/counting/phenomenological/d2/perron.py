"""D2: Perron root of the labelled-path transfer matrix built by tmgen (binary .trans records).
usage: python perron.py PREFIX p1 [p2 ...]     prints, per p, the best tilt X and lambda (min over X), and the
       Collatz-Wielandt bracket [min, max] of (A h)_i / h_i for the final vector (rigorous for that h)."""
import sys, json, math, time
import numpy as np
import scipy.sparse as sp

pre = sys.argv[1]
ps = [float(z) for z in sys.argv[2:]]
dt = np.dtype([("a", "<i4"), ("b", "<i4"), ("e", "u1")])
tr = np.fromfile(pre + ".trans", dtype=dt)
n = int(max(tr["a"].max(), tr["b"].max())) + 1
isE = tr["e"].astype(bool)
A0 = sp.csr_matrix((np.ones(len(tr)), (tr["a"], tr["b"])), shape=(n, n))
order = A0.indices.argsort(kind="stable")      # unused; csr built per weight below


def growth(p, X, v0=None, tol=1e-11):
    w = np.where(isE, p * X, (1 - p) / X)
    A = sp.csr_matrix((w, (tr["a"], tr["b"])), shape=(n, n))
    v = np.ones(n) if v0 is None else v0.copy()
    lam = 0.0
    for it in range(5000):
        u = A @ v
        m = u.max()
        lam_new = m / v.max()
        u /= m
        if it > 30 and abs(lam_new - lam) < tol * lam_new:
            v = u
            lam = lam_new
            break
        v, lam = u, lam_new
    u = A @ v
    r = u / v
    return float(lam), float(r.min()), float(r.max()), v


out = []
for p in ps:
    t0 = time.time()
    best = None
    v = None
    for X in np.geomspace(3.0, 8.0, 21):
        lam, lo, hi, v = growth(p, X, v)
        if best is None or hi < best[0]:
            best = (hi, X, lam, lo)
    X0 = best[1]
    for X in np.geomspace(X0 / 1.06, X0 * 1.06, 15):
        lam, lo, hi, v = growth(p, X, v)
        if hi < best[0]:
            best = (hi, X, lam, lo)
    out.append(dict(prefix=pre, n=n, ntrans=int(len(tr)), p=p, X=best[1], lam=best[2], cw_lo=best[3], cw_hi=best[0],
                    sec=round(time.time() - t0, 1)))
    print(json.dumps(out[-1]), flush=True)
