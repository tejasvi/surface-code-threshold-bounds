"""xcheck2d.py (2026-10-26): independent Python re-implementation of the 2D window rules and state graph
of tm2d.cpp, written from the rule definitions with different algorithms:
  - canonical geodesic Phi: brute force over ALL monotone lattice paths (checks the sorting/exchange argument);
  - (J) matchings: recursive enumeration of ALL perfect matchings (not the bitmask DP);
  - states and transitions rebuilt from scratch; compared with tm2d's dump (PREFIX.states / PREFIX.trans).
Also a DFS completeness check: every labelled walk of length M+2 from the origin that is self-avoiding and has no
excluded window of 2..M edges is a path in the state graph, and every self-avoiding walk of length M+2 in the state
graph has no excluded window.
usage: python xcheck2d.py M PREFIX
"""
import sys, itertools, functools
import numpy as np

DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1)]
NEG = [1, 0, 3, 2]


def phi(v):
    return v[0] + 9 * v[1]


def ephi(a, b):
    return phi(a) + phi(b)


@functools.lru_cache(maxsize=None)
def canon_phi_bf(dx, dy):
    """min Phi over all monotone paths from (0,0) to (dx,dy), Phi relative to the start (0,0)."""
    sx = 0 if dx >= 0 else 1
    sy = 2 if dy >= 0 else 3
    n = abs(dx) + abs(dy)
    best = None
    for xs in itertools.combinations(range(n), abs(dx)):
        x = (0, 0)
        tot = 0
        xs = set(xs)
        for i in range(n):
            d = DIRS[sx] if i in xs else DIRS[sy]
            y = (x[0] + d[0], x[1] + d[1])
            tot += ephi(x, y)
            x = y
        best = tot if best is None else min(best, tot)
    return best if best is not None else 0


def canon_phi(a, b):
    # Phi of a path from a: Phi(path from a) = Phi(path from 0) + 2 * len * phi(a)
    dx, dy = b[0] - a[0], b[1] - a[1]
    return canon_phi_bf(dx, dy) + 2 * (abs(dx) + abs(dy)) * phi(a)


def l1(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def all_matchings(T):
    if not T:
        yield []
        return
    a = T[0]
    for i in range(1, len(T)):
        rest = T[1:i] + T[i + 1:]
        for m in all_matchings(rest):
            yield [(a, T[i])] + m


def excluded(steps, labs):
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
    if nC > 0 and nC - nE == dist and canon_phi(pts[0], pts[m]) + phE < phC:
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
            f = sum(canon_phi(a, b) for a, b in mt)
            if best is None or (c, f) < best:
                best = (c, f)
        cost, f = best if best is not None else (0, 0)
        if nC > cost:
            return True
        if nC == cost and f < phC:
            return True
    if m == 2 and labs[0] and labs[1] and steps[0] != steps[1] and phi(DIRS[steps[1]]) < phi(DIRS[steps[0]]):
        return True
    return False


def walk_ok(steps, labs, M):
    """self-avoiding and no excluded window of 2..M edges"""
    pts = [(0, 0)]
    for s in steps:
        pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
    if len(set(pts)) < len(pts):
        return False
    n = len(steps)
    for j in range(2, M + 1):
        for i0 in range(0, n - j + 1):
            if excluded(steps[i0:i0 + j], labs[i0:i0 + j]):
                return False
    return True


def build(M):
    K = M - 1
    states = []
    for steps in itertools.product(range(4), repeat=K):
        if any(steps[i + 1] == NEG[steps[i]] for i in range(K - 1)):
            continue
        for labs in itertools.product((0, 1), repeat=K):
            if walk_ok(list(steps), list(labs), M):
                states.append((steps, labs))
    index = {s: i for i, s in enumerate(states)}
    trans = set()
    for i, (steps, labs) in enumerate(states):
        pts = [(0, 0)]
        for s in steps:
            pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
        for s4 in range(4):
            if s4 == NEG[steps[-1]]:
                continue
            v = (pts[-1][0] + DIRS[s4][0], pts[-1][1] + DIRS[s4][1])
            if v in pts:
                continue
            for l4 in (0, 1):
                st2 = list(steps) + [s4]
                lb2 = list(labs) + [l4]
                if any(excluded(st2[-j:], lb2[-j:]) for j in range(2, M + 1)):
                    continue
                nxt = (tuple(st2[1:]), tuple(lb2[1:]))
                assert nxt in index, "successor not a state"
                trans.add((i, index[nxt], 1 - l4))
    return states, index, trans


if __name__ == "__main__":
    M = int(sys.argv[1])
    pre = sys.argv[2]
    states, index, trans = build(M)
    # C++ dump
    cst = []
    for line in open(pre + ".states"):
        s, l = line.split()
        cst.append((tuple(int(ch) for ch in s), tuple(1 if ch == "C" else 0 for ch in l)))
    dt = np.dtype([("a", "<i4"), ("b", "<i4"), ("e", "u1")])
    tr = np.fromfile(pre + ".trans", dtype=dt)
    ctrans = set((cst[a], cst[b], int(e)) for a, b, e in zip(tr["a"], tr["b"], tr["e"]))
    ptrans = set((states[a], states[b], e) for a, b, e in trans)
    same_states = set(cst) == set(states)
    same_trans = ctrans == ptrans
    print("M=%d python states %d, C++ states %d, identical: %s; transitions %d / %d, identical: %s"
          % (M, len(states), len(cst), same_states, len(ptrans), len(ctrans), same_trans))
    # DFS completeness for walks of length M+2
    L = M + 2
    n_ok = 0
    n_path = 0
    bad = 0

    def rec(steps, labs):
        global n_ok, n_path, bad
        if len(steps) == L:
            ok = walk_ok(steps, labs, M)
            # is it a path in the state graph?
            K = M - 1
            inpath = True
            for t in range(0, L - K):
                a = (tuple(steps[t:t + K]), tuple(labs[t:t + K]))
                b = (tuple(steps[t + 1:t + 1 + K]), tuple(labs[t + 1:t + 1 + K]))
                if a not in index or b not in index or (index[a], index[b], 1 - labs[t + K]) not in trans:
                    inpath = False
                    break
            pts = [(0, 0)]
            for s in steps:
                pts.append((pts[-1][0] + DIRS[s][0], pts[-1][1] + DIRS[s][1]))
            sa = len(set(pts)) == len(pts)
            if ok:
                n_ok += 1
            if inpath and sa:
                n_path += 1
            if ok != (inpath and sa):
                bad += 1
            return
        for s in range(4):
            if steps and s == NEG[steps[-1]]:
                continue
            for l in (0, 1):
                rec(steps + [s], labs + [l])

    if M <= 6:
        rec([], [])
        print("DFS length %d: walks with all windows ok %d, self-avoiding state-graph paths %d, mismatches %d"
              % (L, n_ok, n_path, bad))
