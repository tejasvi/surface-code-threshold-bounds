"""ruletest_rot.py (2026-10-26): brute-force test of the window rules on small ROTATED surface codes.
Decoding graph (Z errors, X checks) built explicitly by rotgraph_check.build(d), embedded in Z^2 by
(i, j) -> (U, V) = ((i+j)/2, (i-j)/2); smooth sides U - V = -1 and d - 1, rough sides U + V = 0 (b1) and d - 2 (b2).
Phi(C) = sum over edges of phi(end1) + phi(end2), phi(U, V) = U + 9V, a half-edge's outer end being its lattice
neighbour across the rough line. For every error set E: all corrections, the minimizers, the failing ones
(class = parity of half-edges at the x = 0 side), and every Phi-minimal failing minimizer C*. Every simple path of
2..M edges between checks inside E xor C* is tested as a window, with the FULL predicate (xcheck2d.excluded) and with
the SAFE predicate (excluded_safe below; valid for diagonal smooth sides). Expected: SAFE never excludes; FULL may
(the full rules are not valid near the smooth side towards which the canonical choices bulge).
usage: python ruletest_rot.py d M nsamples q seed [maxw_exhaustive]
"""
import sys, itertools, random, functools, os
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from xcheck2d import excluded, DIRS, phi, ephi, l1, all_matchings
from rotgraph_check import build, UV

d, M, ns, q, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5])
maxw = int(sys.argv[6]) if len(sys.argv) > 6 else 0


@functools.lru_cache(maxsize=None)
def minphi_range(dx, dy, lo, hi):
    """min Phi (relative to start 0) over monotone paths 0 -> (dx, dy) with x - y in [lo, hi] at every vertex."""
    sx = 0 if dx >= 0 else 1
    sy = 2 if dy >= 0 else 3
    n = abs(dx) + abs(dy)
    best = None
    for xs in itertools.combinations(range(n), abs(dx)):
        xs = set(xs)
        x = (0, 0)
        tot = 0
        ok = True
        for i in range(n):
            dd = DIRS[sx] if i in xs else DIRS[sy]
            y = (x[0] + dd[0], x[1] + dd[1])
            if not (lo <= y[0] - y[1] <= hi):
                ok = False
                break
            tot += ephi(x, y)
            x = y
        if ok and (best is None or tot < best):
            best = tot
    return best


def canon_phi_safe(a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    lo, hi = min(0, dx - dy), max(0, dx - dy)
    up, dn = minphi_range(dx, dy, lo, hi + 1), minphi_range(dx, dy, lo - 1, hi)
    return max(up, dn) + 2 * (abs(dx) + abs(dy)) * phi(a)


@functools.lru_cache(maxsize=None)
def minphi_ceil(ax, ay, bx, by, ceil):
    """min Phi over monotone paths a -> b with x - y <= ceil at every vertex (absolute Phi); None if none."""
    dx, dy = bx - ax, by - ay
    sx = 0 if dx >= 0 else 1
    sy = 2 if dy >= 0 else 3
    n = abs(dx) + abs(dy)
    best = None
    if ax - ay > ceil:
        return None
    for xs in itertools.combinations(range(n), abs(dx)):
        xs = set(xs)
        x = (ax, ay)
        tot = 0
        ok = True
        for i in range(n):
            dd = DIRS[sx] if i in xs else DIRS[sy]
            y = (x[0] + dd[0], x[1] + dd[1])
            if y[0] - y[1] > ceil:
                ok = False
                break
            tot += ephi(x, y)
            x = y
        if ok and (best is None or tot < best):
            best = tot
    return best


def excluded_reg(steps, labs, ceil):
    """region-aware rules of tm2d_aug.cpp: ceil = largest allowed x - y relative to the window start."""
    m = len(steps)
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
    nC = sum(labs)
    nE = m - nC
    phC = sum(ephi(pts[i], pts[i + 1]) for i in range(m) if labs[i])
    phE = sum(ephi(pts[i], pts[i + 1]) for i in range(m) if not labs[i])
    dist = l1(pts[0], pts[m])
    if nC - nE > dist:
        return True
    if nC > 0 and nC - nE == dist:
        f = minphi_ceil(pts[0][0], pts[0][1], pts[m][0], pts[m][1], ceil)
        if f is not None and f + phE < phC:
            return True
    if nC >= 2:
        T = []
        for i in range(m + 1):
            dg = (labs[i - 1] if i > 0 else 0) + (labs[i] if i < m else 0)
            if dg % 2 == 1:
                T.append(pts[i])
        best = None
        for mt in all_matchings(T):
            c = sum(l1(a, b) for a, b in mt)
            fs = [minphi_ceil(a[0], a[1], b[0], b[1], ceil) for a, b in mt]
            f = None if any(z is None for z in fs) else sum(fs)
            key = (c, f if f is not None else float("inf"))
            if best is None or key < best:
                best = key
        cost, f = best if best is not None else (0, 0)
        if nC > cost:
            return True
        if nC == cost and f != float("inf") and f < phC:
            return True
    if m == 2 and labs[0] and labs[1] and steps[0] != steps[1] and phi(DIRS[steps[1]]) < phi(DIRS[steps[0]]):
        x = DIRS[steps[1]]
        if x[0] - x[1] <= ceil:
            return True
    return False


def excluded_safe(steps, labs):
    m = len(steps)
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
    nC = sum(labs)
    nE = m - nC
    phC = sum(ephi(pts[i], pts[i + 1]) for i in range(m) if labs[i])
    phE = sum(ephi(pts[i], pts[i + 1]) for i in range(m) if not labs[i])
    dist = l1(pts[0], pts[m])
    if nC - nE > dist:
        return True
    if nC > 0 and nC - nE == dist and canon_phi_safe(pts[0], pts[m]) + phE < phC:
        return True
    if nC >= 2:
        T = []
        for i in range(m + 1):
            dg = (labs[i - 1] if i > 0 else 0) + (labs[i] if i < m else 0)
            if dg % 2 == 1:
                T.append(pts[i])
        best = None
        for mt in all_matchings(T):
            c = sum(l1(a, b) for a, b in mt)
            f = sum(canon_phi_safe(a, b) for a, b in mt)
            if best is None or (c, f) < best:
                best = (c, f)
        cost, f = best if best is not None else (0, 0)
        if nC > cost:
            return True
        if nC == cost and f < phC:
            return True
    if m == 2 and labs[0] and labs[1] and steps[0] != steps[1] and phi(DIRS[steps[1]]) < phi(DIRS[steps[0]]):
        fx = DIRS[steps[1]][0] - DIRS[steps[0]][0]
        fy = DIRS[steps[1]][1] - DIRS[steps[0]][1]
        if fx == fy:
            return True
    return False


Xc, q2c = build(d)
checks = sorted(Xc)
cid = {c: k for k, c in enumerate(checks)}
pos = {c: UV(c) for c in checks}
ro_lo, ro_hi = 0, d - 2
edges, outer, side = [], [], []
for qb, cs in sorted(q2c.items()):
    if len(cs) == 2:
        edges.append((cs[0], cs[1])); outer.append(None); side.append(None)
    else:
        c = cs[0]
        u = pos[c]
        cands = [(u[0] + e[0], u[1] + e[1]) for e in DIRS]
        cands = [w for w in cands if not (ro_lo <= w[0] + w[1] <= ro_hi) and -1 <= w[0] - w[1] <= d - 1]
        assert len(cands) >= 1
        edges.append((c, None)); side.append(0 if qb[0] == 0 else 1)
        outer.append(None)  # resolved below (two half-edges of one check take distinct outer points)
# assign outer points: each check's half-edges take its distinct candidate outer points
used = {}
for k, (a, b) in enumerate(edges):
    if b is None:
        u = pos[a]
        cands = [(u[0] + e[0], u[1] + e[1]) for e in DIRS]
        cands = [w for w in cands if not (ro_lo <= w[0] + w[1] <= ro_hi) and -1 <= w[0] - w[1] <= d - 1]
        taken = used.setdefault(a, [])
        w = [w for w in cands if w not in taken][0]
        taken.append(w)
        outer[k] = w
m = len(edges)
assert m <= 63, m
ephi_arr = np.array([phi(pos[a]) + (phi(pos[b]) if b is not None else phi(o)) for (a, b), o in zip(edges, outer)],
                    dtype=np.int64)
left = sum(1 << k for k in range(m) if edges[k][1] is None and side[k] == 0)
Inc = np.zeros((len(checks), m), dtype=np.uint8)
for k, (a, b) in enumerate(edges):
    Inc[cid[a], k] ^= 1
    if b is not None: Inc[cid[b], k] ^= 1
A = Inc.copy()
rows, cols = A.shape
piv = []
r = 0
for c in range(cols):
    pr = None
    for i in range(r, rows):
        if A[i, c]: pr = i; break
    if pr is None: continue
    A[[r, pr]] = A[[pr, r]]
    for i in range(rows):
        if i != r and A[i, c]: A[i] ^= A[r]
    piv.append(c); r += 1
    if r == rows: break
basis = []
for f in [c for c in range(cols) if c not in piv]:
    z = np.zeros(cols, dtype=np.uint8); z[f] = 1
    for i, c in enumerate(piv):
        if A[i, f]: z[c] = 1
    assert not ((Inc.astype(int) @ z) % 2).any()
    basis.append(int(sum(1 << k for k in range(cols) if z[k])))
Z = np.zeros(1, dtype=np.int64)
for b in basis:
    Z = np.concatenate([Z, Z ^ np.int64(b)])
adj = {c: [] for c in checks}
for k, (a, b) in enumerate(edges):
    if b is not None:
        adj[a].append((b, k)); adj[b].append((a, k))
stepdir = {(1, 0): 0, (-1, 0): 1, (0, 1): 2, (0, -1): 3}
stats = dict(E=0, failing=0, Cstar=0, windows=0, viol_full=0, viol_safe=0, viol_reg=0)
ex_reg = []
TOP = d - 1    # largest U - V in the region (the smooth side towards which phi = U + 9V bulges)
ex_full, ex_safe = [], []


def test_E(Emask):
    C = Z ^ np.int64(Emask)
    w = np.bitwise_count(C.astype(np.uint64))
    mins = C[w == w.min()]
    clsE = bin(Emask & left).count("1") & 1
    fail = [int(c) for c in mins if (bin(int(c) & left).count("1") & 1) != clsE]
    stats["E"] += 1
    if not fail:
        return
    stats["failing"] += 1
    fa = np.array(fail, dtype=np.int64)
    bits = ((fa[:, None] >> np.arange(m)) & 1).astype(np.int64)
    ph = bits @ ephi_arr
    for Cs in fa[ph == ph.min()]:
        Cs = int(Cs)
        stats["Cstar"] += 1
        R = Cs ^ Emask

        def dfs(pv, pe):
            if len(pe) >= 2:
                steps = []
                for i in range(len(pe)):
                    a, b = pos[pv[i]], pos[pv[i + 1]]
                    steps.append(stepdir[(b[0] - a[0], b[1] - a[1])])
                labs = [1 if (Cs >> k) & 1 else 0 for k in pe]
                stats["windows"] += 1
                if excluded(steps, labs):
                    stats["viol_full"] += 1
                    if len(ex_full) < 3: ex_full.append(([pos[v] for v in pv], labs))
                st0 = pos[pv[0]]
                if excluded_reg(steps, labs, TOP - (st0[0] - st0[1])):
                    stats["viol_reg"] += 1
                    if len(ex_reg) < 3: ex_reg.append(([pos[v] for v in pv], labs))
                if excluded_safe(steps, labs):
                    stats["viol_safe"] += 1
                    if len(ex_safe) < 3: ex_safe.append(([pos[v] for v in pv], labs))
            if len(pe) == M:
                return
            for (v, k) in adj[pv[-1]]:
                if (R >> k) & 1 and v not in pv:
                    dfs(pv + [v], pe + [k])
        for v0 in checks:
            dfs([v0], [])


rng = random.Random(seed)
if maxw:
    for wgt in range(1, maxw + 1):
        for S in itertools.combinations(range(m), wgt):
            test_E(sum(1 << k for k in S))
for _ in range(ns):
    Em = 0
    for k in range(m):
        if rng.random() < q: Em |= 1 << k
    test_E(Em)
print(dict(d=d, M=M, edges=m, cycle_dim=len(basis), q=q, seed=seed, maxw=maxw, **stats))
for e in ex_full: print("FULL-rule exclusion on a genuine window:", e)
for e in ex_safe: print("SAFE-rule exclusion on a genuine window (would be a counterexample):", e)
for e in ex_reg: print("REGION-AWARE exclusion on a genuine window (would be a counterexample):", e)
