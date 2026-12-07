"""check_seam.py: independent Python implementation of the torus seam rules (true Phi with phi = x_rep, a concrete
L = 5000; seam offset q of a vertex: x_rep = q if q >= 0 else L + q), brute force over all monotone paths and all
perfect matchings; compares with test_seam's decisions (computed with L = 10^6 in exact integers).
usage: python check_seam.py DECISIONS_FILE"""
import sys, itertools, functools, os
sys.path.insert(0, os.path.dirname(__file__))
from xcheck2d import DIRS, l1, all_matchings
L = 5000


def ph(q):
    return q if q >= 0 else L + q


@functools.lru_cache(maxsize=None)
def minphi(ax, ay, bx, by, o0):
    dx, dy = bx - ax, by - ay
    sx = 0 if dx >= 0 else 1
    sy = 2 if dy >= 0 else 3
    n = abs(dx) + abs(dy)
    best = None
    for xs in itertools.combinations(range(n), abs(dx)):
        xs = set(xs); x = (ax, ay); tot = 0
        for i in range(n):
            d = DIRS[sx] if i in xs else DIRS[sy]
            y = (x[0] + d[0], x[1] + d[1])
            tot += ph(o0 + x[0]) + ph(o0 + y[0]); x = y
        best = tot if best is None else min(best, tot)
    return best if best is not None else 0


def excluded(steps, labs, o0):
    m = len(steps)
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
    e = lambda i: ph(o0 + pts[i][0]) + ph(o0 + pts[i + 1][0])
    nC = sum(labs); nE = m - nC
    phC = sum(e(i) for i in range(m) if labs[i]); phE = sum(e(i) for i in range(m) if not labs[i])
    dist = l1(pts[0], pts[m])
    if nC - nE > dist:
        return True
    if nC > 0 and nC - nE == dist and minphi(pts[0][0], pts[0][1], pts[m][0], pts[m][1], o0) + phE < phC:
        return True
    if nC >= 2:
        T = [pts[i] for i in range(m + 1) if ((labs[i - 1] if i > 0 else 0) + (labs[i] if i < m else 0)) % 2 == 1]
        best = None
        for mt in all_matchings(T):
            c = sum(l1(a, b) for a, b in mt); f = sum(minphi(a[0], a[1], b[0], b[1], o0) for a, b in mt)
            if best is None or (c, f) < best:
                best = (c, f)
        cost, f = best if best is not None else (0, 0)
        if nC > cost:
            return True
        if nC == cost and f < phC:
            return True
    if m == 2 and labs[0] and labs[1] and steps[0] != steps[1]:
        x = (pts[0][0] + DIRS[steps[1]][0], pts[0][1] + DIRS[steps[1]][1])
        if ph(o0 + x[0]) < ph(o0 + pts[1][0]):
            return True
    return False


n = bad = 0
for line in open(sys.argv[1]):
    s, l, o0, e = line.split()
    r = excluded([int(ch) for ch in s], [int(ch) for ch in l], int(o0))
    n += 1
    if r != (e == "1"):
        bad += 1
        if bad <= 5:
            print("MISMATCH", s, l, o0, e, r)
print("decisions compared %d, mismatches %d" % (n, bad))
