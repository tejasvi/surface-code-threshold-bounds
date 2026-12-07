"""ruletest2d.py (2026-10-26): brute-force test of the window rules on small planar codes.
Unrotated planar code: checks (x, y), 1 <= x <= nx, 1 <= y <= ny; bulk edges between nearest neighbours; half-edges
from column 1 to b1 and from column nx to b2 (no parity constraint at b1, b2). Class = parity of the half-edges at b1.
For each error set E: all corrections C with dC = dE (E xor cycle space); minimizers = least |C| (uniform weights);
failing = class(C) != class(E). For every Phi-minimal failing minimizer C* (Phi(C) = sum over edges of
phi(end1) + phi(end2), phi(x, y) = x + 9y, half-edges ending at x = 0 or nx + 1), every simple path of 2..M bulk edges
inside E xor C* is tested as a window with labels E (edge in E) / C (edge in C*), using the INDEPENDENT predicate of
xcheck2d.py. A window that the rules exclude would be a counterexample to the rule derivations.
usage: python ruletest2d.py nx ny M nsamples q seed [maxw_exhaustive]
"""
import sys, itertools, random
import numpy as np
sys.path.insert(0, __import__("os").path.dirname(__file__))
from xcheck2d import excluded, DIRS

nx, ny, M, ns, q, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6])
maxw = int(sys.argv[7]) if len(sys.argv) > 7 else 0
V = [(x, y) for x in range(1, nx + 1) for y in range(1, ny + 1)]
vid = {v: i for i, v in enumerate(V)}
edges = []          # (a, b) with b = None for half-edges; outer end position for Phi
outer = []
for x in range(1, nx + 1):
    for y in range(1, ny + 1):
        if x < nx: edges.append(((x, y), (x + 1, y))); outer.append(None)
        if y < ny: edges.append(((x, y), (x, y + 1))); outer.append(None)
for y in range(1, ny + 1):
    edges.append(((1, y), None)); outer.append((0, y))
    edges.append(((nx, y), None)); outer.append((nx + 1, y))
m = len(edges)
assert m <= 63
phi = lambda v: v[0] + 9 * v[1]
ephi = np.array([phi(a) + phi(b if b is not None else o) for (a, b), o in zip(edges, outer)], dtype=np.int64)
left = 0
for k, ((a, b), o) in enumerate(zip(edges, outer)):
    if b is None and o[0] == 0: left |= 1 << k
# incidence over GF(2): rows = checks
Inc = np.zeros((len(V), m), dtype=np.uint8)
for k, (a, b) in enumerate(edges):
    Inc[vid[a], k] ^= 1
    if b is not None: Inc[vid[b], k] ^= 1
# null space basis over GF(2)
A = Inc.copy() % 2
rows, cols = A.shape
piv = []
r = 0
A = A.astype(np.uint8)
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
free = [c for c in range(cols) if c not in piv]
basis = []
for f in free:
    z = np.zeros(cols, dtype=np.uint8); z[f] = 1
    for i, c in enumerate(piv):
        if A[i, f]: z[c] = 1
    assert not ((Inc.astype(int) @ z) % 2).any()
    basis.append(int(sum(1 << k for k in range(cols) if z[k])))
dim = len(basis)
# all cycle-space elements as int64
Z = np.zeros(1, dtype=np.int64)
for b in basis:
    Z = np.concatenate([Z, Z ^ np.int64(b)])
bitsZ = ((Z[:, None] >> np.arange(m)) & 1).astype(np.int64)


def phi_of(arr):
    bits = ((arr[:, None] >> np.arange(m)) & 1).astype(np.int64)
    return bits @ ephi


adj = {v: [] for v in V}
for k, (a, b) in enumerate(edges):
    if b is not None:
        adj[a].append((b, k)); adj[b].append((a, k))
stepdir = {(1, 0): 0, (-1, 0): 1, (0, 1): 2, (0, -1): 3}

stats = dict(E=0, failing=0, Cstar=0, windows=0, violations=0)
viol_examples = []


def test_E(Emask):
    C = Z ^ np.int64(Emask)
    w = np.bitwise_count(C.astype(np.uint64)) if hasattr(np, "bitwise_count") else np.array([bin(int(c)).count("1") for c in C])
    wmin = w.min()
    mins = C[w == wmin]
    clsE = bin(Emask & left).count("1") & 1
    cls = np.array([bin(int(c) & left).count("1") & 1 for c in mins])
    fail = mins[cls != clsE]
    stats["E"] += 1
    if len(fail) == 0:
        return
    stats["failing"] += 1
    ph = phi_of(fail)
    for Cs in fail[ph == ph.min()]:
        stats["Cstar"] += 1
        Cs = int(Cs)
        R = Cs ^ Emask
        # simple paths of 2..M bulk edges inside R
        def dfs(path_v, path_e):
            if len(path_e) >= 2:
                steps = [stepdir[(path_v[i + 1][0] - path_v[i][0], path_v[i + 1][1] - path_v[i][1])] for i in range(len(path_e))]
                labs = [1 if (Cs >> k) & 1 else 0 for k in path_e]
                for k in path_e:
                    assert ((Cs >> k) & 1) != ((Emask >> k) & 1)
                stats["windows"] += 1
                if excluded(steps, labs):
                    stats["violations"] += 1
                    if len(viol_examples) < 5:
                        viol_examples.append((bin(Emask), bin(Cs), path_v, labs))
            if len(path_e) == M:
                return
            u = path_v[-1]
            for (v, k) in adj[u]:
                if (R >> k) & 1 and v not in path_v:
                    dfs(path_v + [v], path_e + [k])
        for v0 in V:
            dfs([v0], [])


rng = random.Random(seed)
if maxw:
    for wgt in range(1, maxw + 1):
        for S in itertools.combinations(range(m), wgt):
            test_E(sum(1 << k for k in S))
for _ in range(ns):
    Emask = 0
    for k in range(m):
        if rng.random() < q: Emask |= 1 << k
    test_E(Emask)
print(dict(nx=nx, ny=ny, M=M, edges=m, cycle_dim=dim, q=q, seed=seed, maxw_exhaustive=maxw, **stats))
for ex in viol_examples:
    print("VIOLATION", ex)
