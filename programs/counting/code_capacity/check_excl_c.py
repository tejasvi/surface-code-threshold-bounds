"""check_excl_c.py: compare tm2d_aug.cpp's excluded_c decisions (from test_excl) with an independent Python
implementation of the region-aware rules (brute force over all monotone paths and all perfect matchings).
usage: python check_excl_c.py DECISIONS_FILE"""
import sys, itertools, functools, os
sys.path.insert(0, os.path.dirname(__file__))
from xcheck2d import DIRS, phi, ephi, l1, all_matchings


@functools.lru_cache(maxsize=None)
def minphi_ceil(ax, ay, bx, by, ceil):
    dx, dy = bx - ax, by - ay
    sx = 0 if dx >= 0 else 1
    sy = 2 if dy >= 0 else 3
    n = abs(dx) + abs(dy)
    if ax - ay > ceil:
        return None
    best = None
    for xs in itertools.combinations(range(n), abs(dx)):
        xs = set(xs); x = (ax, ay); tot = 0; ok = True
        for i in range(n):
            dd = DIRS[sx] if i in xs else DIRS[sy]
            y = (x[0] + dd[0], x[1] + dd[1])
            if y[0] - y[1] > ceil:
                ok = False; break
            tot += ephi(x, y); x = y
        if ok and (best is None or tot < best):
            best = tot
    return best


def excluded_reg(steps, labs, ceil):
    m = len(steps)
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
    nC = sum(labs); nE = m - nC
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
            f = float("inf") if any(z is None for z in fs) else sum(fs)
            if best is None or (c, f) < best:
                best = (c, f)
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


n = bad = 0
for line in open(sys.argv[1]):
    s, l, ce, e = line.split()
    steps = [int(ch) for ch in s]; labs = [int(ch) for ch in l]
    py = excluded_reg(steps, labs, int(ce))
    n += 1
    if py != (e == "1"):
        bad += 1
        if bad <= 5: print("MISMATCH", s, l, ce, e, py)
print("decisions compared %d, mismatches %d" % (n, bad))
