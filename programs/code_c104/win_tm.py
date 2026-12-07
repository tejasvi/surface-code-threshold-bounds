"""Exact reference for rectangle windows with a free vertex: column transfer matrix over the horizontal-edge
occupation of a broken line (2^ny states x vertical carry), vertex by vertex.  All terms are POSITIVE, so float64
with per-vertex rescaling is exact to ~1e-15 relative per operation (no cancellation); mpmath variant for checks.

Model (same as dual_rect): vertices (x, y) of an nx x ny rectangle, bulk edges of weight y, at vertex (x, y) a
bundle of cm[x, y] actual cut edges to f (weight y each, no parity constraint at f).  Pins:
    pin_b: dict {('h'|'v', x, y): 0/1}  (bulk edge (x,y)-(x+1,y) or (x,y)-(x,y+1) fixed)
    pin_c: dict {(x, y): bits}          (bundle fixed to the pattern bits (tuple of 0/1 per actual edge); weight
                                         y^{sum bits})
Returns ln Z(D) restricted to the pins."""
import numpy as np
from math import comb


def lnZ_tm(nx, ny, cm, D, q, pin_b=None, pin_c=None, mp=False):
    y = q / (1 - q)
    pin_b = pin_b or {}
    pin_c = pin_c or {}
    if mp:
        import mpmath
        mpmath.mp.dps = 40
        one = mpmath.mpf(1); yv = mpmath.mpf(q) / (1 - mpmath.mpf(q))
    else:
        one = 1.0; yv = y
    S = 1 << ny
    if mp:
        V = [[mpmath.mpf(0)] * 2 for _ in range(S)]
        V[0][0] = one
    else:
        V = np.zeros((S, 2)); V[0, 0] = 1.0
    logscale = 0.0
    idx = np.arange(S)
    sub = [[idx[((idx >> yy) & 1) == h] for h in (0, 1)] for yy in range(ny)]
    for x in range(nx):
        for yy in range(ny):
            m = int(cm[x, yy])
            if (x, yy) in pin_c:
                k = int(sum(pin_c[(x, yy)]))
                W = [0, 0]; W[k % 2] = yv ** k
            else:
                W = [sum(comb(m, k) * yv ** k for k in range(0, m + 1, 2)),
                     sum(comb(m, k) * yv ** k for k in range(1, m + 1, 2))]
            hos = [0, 1] if x + 1 < nx else [0]
            if ('h', x, yy) in pin_b:
                hos = [pin_b[('h', x, yy)]]
            vos = [0, 1] if yy + 1 < ny else [0]
            if ('v', x, yy) in pin_b:
                vos = [pin_b[('v', x, yy)]]
            d = int(D[x, yy])
            bit = 1 << yy
            if mp:
                N = [[mpmath.mpf(0)] * 2 for _ in range(S)]
                for s in range(S):
                    hin = (s >> yy) & 1
                    for vin in (0, 1):
                        val = V[s][vin]
                        if val == 0:
                            continue
                        for ho in hos:
                            for vo in vos:
                                b = (hin + vin + ho + vo + d) % 2
                                w = W[b]
                                if w == 0:
                                    continue
                                s2 = (s & ~bit) | (ho << yy)
                                N[s2][vo] += val * w * (yv ** (ho + vo))
                V = N
                if yy == ny - 1:
                    for s in range(S):
                        V[s][1] = mpmath.mpf(0)
            else:
                N = np.zeros((S, 2))
                for hin in (0, 1):
                    ss = sub[yy][hin]
                    for vin in (0, 1):
                        val = V[ss, vin]
                        for ho in hos:
                            s2 = (ss & ~bit) | (ho << yy)
                            for vo in vos:
                                b = (hin + vin + ho + vo + d) % 2
                                w = W[b] * (yv ** (ho + vo))
                                if w != 0:
                                    N[s2, vo] += val * w
                V = N
                if yy == ny - 1:
                    V[:, 1] = 0.0
                mx = V.max()
                if mx > 0:
                    V = V / mx; logscale += np.log(mx)
    if mp:
        return float(mpmath.log(V[0][0])) + logscale, V[0][0]
    return float(np.log(V[0, 0])) + logscale, None


def brute(nx, ny, cm, D, q, pin_b=None, pin_c=None):
    """Enumerate all configurations (tiny windows only)."""
    import itertools
    y = q / (1 - q)
    pin_b = pin_b or {}; pin_c = pin_c or {}
    edges = []
    for x in range(nx):
        for yy in range(ny):
            if x + 1 < nx:
                edges.append(('h', x, yy))
            if yy + 1 < ny:
                edges.append(('v', x, yy))
    cuts = [(x, yy, j) for x in range(nx) for yy in range(ny) for j in range(int(cm[x, yy]))]
    Z = 0.0
    for bits in itertools.product((0, 1), repeat=len(edges) + len(cuts)):
        deg = np.zeros((nx, ny), np.int64)
        ok = True
        for e, b in zip(edges, bits[:len(edges)]):
            if e in pin_b and pin_b[e] != b:
                ok = False; break
            if b:
                k, x, yy = e
                deg[x, yy] += 1
                if k == 'h':
                    deg[x + 1, yy] += 1
                else:
                    deg[x, yy + 1] += 1
        if not ok:
            continue
        pat = {}
        for c, b in zip(cuts, bits[len(edges):]):
            pat.setdefault((c[0], c[1]), []).append(b)
            if b:
                deg[c[0], c[1]] += 1
        for key, pb in pin_c.items():
            if tuple(pat.get(key, [])) != tuple(pb):
                ok = False
        if not ok:
            continue
        if np.array_equal(deg % 2, np.asarray(D, np.int64) % 2):
            Z += y ** sum(bits)
    return np.log(Z) if Z > 0 else -np.inf
