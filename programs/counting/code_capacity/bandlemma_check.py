"""bandlemma_check.py (2026-10-26): brute-force check of the band lemma (CC2D_NOTE_v6, Sec. 5.3).
For a = (0,0) and every b = (dx, dy) with 1 <= |dx| + |dy| <= N, and every ceiling c from max(xy(a), xy(b)) up to
max + N + 1 (beyond that the ceiling never binds), enumerate ALL monotone lattice paths from a to b whose vertices all
have xy = x - y <= c, take the least Phi (phi = x + 9y; Phi = sum over edges of phi(end1) + phi(end2)), and check that
EVERY minimizing path has profile minimum >= min(xy(a), xy(b), c - 1). For c >= max + N the bound is checked as
min(xy(a), xy(b)) (bulge lemma). Also checks the (S) claim: an excluded corner (perpendicular steps e1, e2 with
phi(e2) < phi(e1)) has its fourth corner u + e2 at xy >= xy(middle vertex u + e1).
usage: python bandlemma_check.py N [mutant]
With "mutant" the claimed bound is the too-strong min(xy(a), xy(b)) for every ceiling, which must produce violations
(this shows the check can fail).
"""
import sys, itertools, json

N = int(sys.argv[1])
MUTANT = len(sys.argv) > 2 and sys.argv[2] == "mutant"


def phi(p):
    return p[0] + 9 * p[1]


def xy(p):
    return p[0] - p[1]


cases = minimizers = viol = nopath = 0
for dx in range(-N, N + 1):
    for dy in range(-N, N + 1):
        if not 1 <= abs(dx) + abs(dy) <= N:
            continue
        sx, sy = ((1 if dx > 0 else -1), 0), (0, (1 if dy > 0 else -1))
        nx, ny = abs(dx), abs(dy)
        a, b = (0, 0), (dx, dy)
        hi = max(xy(a), xy(b))
        allpaths = []
        for pos in itertools.combinations(range(nx + ny), nx):
            ps, p, pts = set(pos), a, [a]
            for i in range(nx + ny):
                st = sx if i in ps else sy
                p = (p[0] + st[0], p[1] + st[1])
                pts.append(p)
            F = sum(phi(pts[i]) + phi(pts[i + 1]) for i in range(len(pts) - 1))
            allpaths.append((F, max(xy(q) for q in pts), min(xy(q) for q in pts)))
        for c in range(hi, hi + N + 2):
            ok = [(F, lo) for (F, top, lo) in allpaths if top <= c]
            cases += 1
            if not ok:
                nopath += 1
                continue
            best = min(F for F, lo in ok)
            lb = min(xy(a), xy(b)) if (c >= hi + N or MUTANT) else min(xy(a), xy(b), c - 1)
            for F, lo in ok:
                if F == best:
                    minimizers += 1
                    if lo < lb:
                        viol += 1
                        if not MUTANT or viol <= 3:
                            print("VIOLATION", dx, dy, c, F, lo, lb, flush=True)
dirs = [(1, 0), (-1, 0), (0, 1), (0, -1)]
s_checked = s_viol = 0
for e1 in dirs:
    for e2 in dirs:
        if e1[0] * e2[0] + e1[1] * e2[1] != 0 or phi(e2) >= phi(e1):
            continue
        s_checked += 1
        if xy(e2) < xy(e1):
            s_viol += 1
            print("S VIOLATION", e1, e2, flush=True)
print(json.dumps(dict(N=N, mutant=MUTANT, pairs_and_ceilings=cases, no_path_under_ceiling=nopath, minimizers_checked=minimizers,
                      violations=viol, s_corners_checked=s_checked, s_violations=s_viol)), flush=True)
