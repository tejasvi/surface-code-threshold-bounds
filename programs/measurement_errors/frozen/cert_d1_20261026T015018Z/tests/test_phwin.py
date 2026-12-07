"""developer 2: checks of src/phwin.py on small instances.
T1 window validity: each window correction has boundary = window syndrome off the boundary-matched vertices.
T2 long(c): fast path + exact routine vs an independent BFS (all F-paths inside clipped N_1(c)), on random samples
   and on samples with a planted long F-string (E-string that stage 1 leaves in place is not needed: we plant F
   directly by XOR-ing a string into C0, which tests the event code only).
T3 joint vs single-target patches on the same errors: identical (flagged, long) for every target.
T4 determinism: same seed, same events.
usage: python test_phwin.py SEED"""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.dirname(
    __import__("os").path.abspath(__file__))), "src"))                    # ../src relative to this test
from collections import deque
import numpy as np
import phwin

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
rng = np.random.default_rng(seed)
fails = []


def window_validity(P, D):
    bad = 0
    for w in P.wins:
        m = P.mcache[w["key"]]
        syn = D[w["sl"]].ravel()
        ed = m.decode_to_edges_array(syn)
        deg = np.zeros(len(syn), np.int64)          # internal edges only
        for a, b in ed:
            if a >= 0 and b >= 0:
                deg[a] += 1
                deg[b] += 1
        bnd_matched = set(int(a) for a, b in ed if b < 0) | set(int(b) for a, b in ed if a < 0)
        par = (deg % 2).astype(np.uint8)
        diff = np.nonzero(par != syn)[0]
        # a vertex matched to the boundary has an odd number of boundary edges at it; parity of internal
        # edges differs from syn exactly there
        if set(int(x) for x in diff) != bnd_matched:
            bad += 1
    return bad


def bfs_long(P, Fx, Fy, Ft, btx):
    L = P.L
    WT, WX = P.code
    bt, bx = btx
    cabs = np.array([bt * L, bx * L, 0])
    lo = np.array([max(0, (bt - 1) * L), max(0, (bx - 1) * L), -L])
    hi = np.array([min(WT, (bt + 2) * L), min(WX, (bx + 2) * L), 2 * L])
    org = P.org

    def inside(v):
        return all(lo[a] <= v[a] < hi[a] for a in range(3))

    def fedge(u, a):          # F value of edge from u (abs) along +axis a
        q = u - org
        F = (Ft, Fx, Fy)[a]
        if any(q[i] < 0 or q[i] >= F.shape[i] for i in range(3)):
            return False
        return bool(F[q[0], q[1], q[2]])

    seen = set()
    dq = deque()
    for t in range(L):
        for x in range(L):
            for y in range(L):
                v = (cabs[0] + t, cabs[1] + x, cabs[2] + y)
                seen.add(v)
                dq.append(v)
    while dq:
        v = dq.popleft()
        va = np.array(v)
        d = np.max(np.maximum(cabs - va, va - (cabs + L - 1)))
        if d >= L:
            return True
        for a in range(3):
            e = np.zeros(3, int)
            e[a] = 1
            for sgn in (1, -1):
                w = va + sgn * e
                if not inside(w):
                    continue
                base = va if sgn == 1 else w
                if fedge(base, a):
                    tw = tuple(int(z) for z in w)
                    if tw not in seen:
                        seen.add(tw)
                        dq.append(tw)
    return False


# ---------------- T1, T2, T4 on a joint patch
L, R, p = 7, 3, 0.03
targets = [(bt, bx) for bt in range(5) for bx in range(5)]
P = phwin.Patch(L, R, 5, 5, targets, p)
nb1 = nb2 = 0
nlong = 0
for it in range(6):
    Ex, Ey, Et = P.sample(rng)
    D = P.boundary(Ex, Ey, Et, P.shape)
    nb1 += window_validity(P, D)
    Cx, Cy, Ct = P.stage1(D)
    if it >= 3:                      # plant a long F string through target (2,2) along Y and one along t
        b0 = np.array([2 * L, 2 * L, 0]) - P.org
        Cy[b0[0] + 1, b0[1] + 2, b0[2] + 1: b0[2] + 1 + 2 * L] ^= True
        Ct[b0[0] + 3: b0[0] + 3 + 2 * L, b0[1] + 4, b0[2] + 2] ^= True
        if it == 5:                  # and one leaving target (0,0) towards the clipped corner (no outer layer)
            b1 = np.array([0, 0, 0]) - P.org
            Cx[b1[0] + 1, b1[1]: b1[1] + 2 * L - 1, b1[2] + 3] ^= True
    ev = P.events(Ex, Ey, Et, D, Cx, Cy, Ct)
    Fx, Fy, Ft = Ex ^ Cx, Ey ^ Cy, Et ^ Ct
    for t in targets:
        lb = bfs_long(P, Fx, Fy, Ft, t)
        nlong += lb
        if lb != ev[t][1]:
            nb2 += 1
            fails.append(("T2", it, t, ev[t][1], lb))
print("T1 window validity: bad windows", nb1, "of", 6 * len(P.wins))
print("T2 long: mismatches", nb2, "of", 6 * len(targets), "; BFS long events", nlong)
if nb1:
    fails.append(("T1", nb1))

# ---------------- T3 joint vs single-target patches on the same errors
L, R, p = 9, 4, 0.025
PJ = phwin.Patch(L, R, 5, 5, targets, p)
nm = 0
nflag = 0
for it in range(3):
    Ex, Ey, Et = PJ.sample(rng)
    D = PJ.boundary(Ex, Ey, Et, PJ.shape)
    evJ = PJ.events(Ex, Ey, Et, D, *PJ.stage1(D))
    for t in [(2, 2), (0, 0), (1, 2), (4, 3), (2, 4)]:
        PS = phwin.Patch(L, R, 5, 5, [t], p)
        off = PS.org - PJ.org
        sh = PS.shape
        sx = Ex[off[0]:off[0] + sh[0], off[1]:off[1] + sh[1] - 1, off[2]:off[2] + sh[2]]
        sy = Ey[off[0]:off[0] + sh[0], off[1]:off[1] + sh[1], off[2]:off[2] + sh[2] - 1]
        st = Et[off[0]:off[0] + sh[0] - 1, off[1]:off[1] + sh[1], off[2]:off[2] + sh[2]]
        DS = PS.boundary(sx, sy, st, sh)
        evS = PS.events(sx, sy, st, DS, *PS.stage1(DS))
        nflag += evS[t][0]
        if evS[t] != evJ[t]:
            nm += 1
            fails.append(("T3", it, t, evS[t], evJ[t]))
print("T3 joint vs single: mismatches", nm, "of 15; flagged in singles", nflag)

# ---------------- T4 determinism
P2 = phwin.Patch(7, 3, 5, 5, [(2, 2), (1, 1)], 0.03)
a = P2.run_one(np.random.default_rng(99))
b = P2.run_one(np.random.default_rng(99))
print("T4 determinism:", a == b)
if a != b:
    fails.append(("T4",))
print("VERDICT:", "ALL PASS" if not fails else "FAIL %s" % fails[:5])
