"""D2: growth rate of labelled failure paths on the bulk cubic lattice (phenomenological noise, p = q,
uniform matching weights), in the labelled-path scheme of the team's v3 paper (release_v3/paper/threshold.tex,
Sec. 7: windows of 2..M edges, exclusion rules (M), (J), (S); criterion with memory).

Failure path gamma (simple, b1 -> b2) in E xor C*, C* the Phi-minimal failing minimizer; E-edges in E, C-edges in C*
(hence not in E).  i.i.d. edges: P(S in E, gamma\\S outside E) = p^|S| (1-p)^|gamma\\S|, and |S| >= |gamma\\S|,
so with a free tilt X >= 1 the labelled weights are  omega_E = p X,  omega_C = (1-p)/X.
Window rules (uniform weights: every window sigma of gamma with v_start, v_end):
  (M) n_C - n_E <= d(v_start, v_end)       (alternative route; Lemma 7.1(a) of v3 with uniform weights)
  (J) n_C <= min re-pairing cost of the odd vertices T(sigma) of sigma_C   (Lemma 7.1(b))
  (S) a CC corner u-b-w turning between two axes needs phi(b) < phi(x), x = u + (w - b) the opposite corner
      (Phi-minimal failing minimizer; phi linear, generic)
State = last K steps + labels (K = M - 1); successor = one more step (non-backtracking, no return to the K+1 last
vertices) whose windows of 2..M edges ending at the new vertex are not excluded.
usage: python tm_bulk.py M p [X]      (no X: minimise over X)"""
import sys, itertools, math, json, time
import numpy as np
import scipy.sparse as sp
from scipy.sparse.linalg import eigs

DIRS = np.array([(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)])   # (t, X, Y)
PHI = np.array([81, 1, 9])                                                            # phi(t,X,Y) = 81t + X + 9Y
NEG = [1, 0, 3, 2, 5, 4]


def l1(v):
    return int(np.abs(v).sum())


def min_pairing(T):
    """min-cost perfect matching (l1) of an even list of points; |T| <= 6 here."""
    if not T:
        return 0
    a = T[0]
    best = math.inf
    for i in range(1, len(T)):
        rest = T[1:i] + T[i + 1:]
        c = l1(a - T[i]) + min_pairing(rest)
        best = min(best, c)
    return best


RULES = "MJS"          # set from argv: subset of M, J, S, P (P = Phi tie-break for tight (M) and (J) windows)


def phi_edge(u, v):
    """Phi contribution of edge {u, v}: phi(u) + phi(v)."""
    return int(PHI @ (u + v))


def canon_geodesic_phi(a, b):
    """minimum of Phi over l1 geodesics (monotone paths) from a to b: steps sorted by phi increment, ascending."""
    d = b - a
    steps = []
    for ax in range(3):
        if d[ax] != 0:
            e = np.zeros(3, int)
            e[ax] = 1 if d[ax] > 0 else -1
            steps += [e] * abs(int(d[ax]))
    steps.sort(key=lambda e: int(PHI @ e))
    tot, x = 0, a.copy()
    for e in steps:
        tot += phi_edge(x, x + e)
        x = x + e
    return tot


def min_pairing_phi(T):
    """(min cost, min Phi among min-cost pairings) for an even list of points, canonical geodesics per pair."""
    if not T:
        return 0, 0
    a = T[0]
    best = (math.inf, math.inf)
    for i in range(1, len(T)):
        rest = T[1:i] + T[i + 1:]
        c, f = min_pairing_phi(rest)
        cand = (l1(a - T[i]) + c, canon_geodesic_phi(a, T[i]) + f)
        best = min(best, cand)
    return best


def window_excluded(steps, labs):
    """steps: list of direction indices (window edges in order), labs: 'E'/'C' per edge."""
    m = len(steps)
    pts = [np.zeros(3, int)]
    for s in steps:
        pts.append(pts[-1] + DIRS[s])
    nC = labs.count("C")
    nE = m - nC
    dist = l1(pts[-1] - pts[0])
    phiC = sum(phi_edge(pts[i], pts[i + 1]) for i in range(m) if labs[i] == "C")
    phiE = sum(phi_edge(pts[i], pts[i + 1]) for i in range(m) if labs[i] == "E")
    # (M)
    if "M" in RULES:
        if nC - nE > dist:
            return True
        if "P" in RULES and nC - nE == dist and nC > 0:
            if canon_geodesic_phi(pts[0], pts[-1]) + phiE < phiC:
                return True
    # (J)
    if "J" in RULES and nC >= 2:
        deg = {}
        for i in range(m):
            if labs[i] == "C":
                for v in (tuple(pts[i]), tuple(pts[i + 1])):
                    deg[v] = deg.get(v, 0) + 1
        T = [np.array(v) for v, d in deg.items() if d % 2 == 1]
        c, f = min_pairing_phi(T)
        if nC > c:
            return True
        if "P" in RULES and nC == c and f < phiC:
            return True
    # (S) on the last corner only (the window of 2 edges ending at the head is tested when m == 2)
    if "S" in RULES and m == 2 and labs[0] == "C" and labs[1] == "C" and steps[0] != steps[1]:
        if PHI @ DIRS[steps[1]] < PHI @ DIRS[steps[0]]:
            return True
    return False


def build(M):
    K = M - 1
    states = []
    for steps in itertools.product(range(6), repeat=K):
        if any(steps[i + 1] == NEG[steps[i]] for i in range(K - 1)):
            continue
        pts = [np.zeros(3, int)]
        for s in steps:
            pts.append(pts[-1] + DIRS[s])
        if len({tuple(p) for p in pts}) < K + 1:
            continue
        for labs in itertools.product("EC", repeat=K):
            # the state itself must be a legal labelled path (its own windows not excluded)
            ok = True
            for j in range(2, K + 1):
                for i0 in range(0, K - j + 1):
                    if window_excluded(list(steps[i0:i0 + j]), list(labs[i0:i0 + j])):
                        ok = False
            if ok:
                states.append((steps, labs))
    index = {s: i for i, s in enumerate(states)}
    rows, cols, labsE = [], [], []
    for i, (steps, labs) in enumerate(states):
        pts = [np.zeros(3, int)]
        for s in steps:
            pts.append(pts[-1] + DIRS[s])
        for s4 in range(6):
            if s4 == NEG[steps[-1]]:
                continue
            v4 = pts[-1] + DIRS[s4]
            if any((v4 == p).all() for p in pts):
                continue
            for l4 in "EC":
                st2 = list(steps) + [s4]
                lb2 = list(labs) + [l4]
                bad = False
                for j in range(2, M + 1):
                    if window_excluded(st2[-j:], lb2[-j:]):
                        bad = True
                        break
                if bad:
                    continue
                nxt = (tuple(st2[1:]), tuple(lb2[1:]))
                if nxt not in index:
                    continue
                rows.append(i)
                cols.append(index[nxt])
                labsE.append(l4 == "E")
    return states, np.array(rows), np.array(cols), np.array(labsE)


def growth(n, rows, cols, isE, p, X):
    w = np.where(isE, p * X, (1 - p) / X)
    A = sp.csr_matrix((w, (rows, cols)), shape=(n, n))
    v = np.ones(n)
    lam = 0.0
    for it in range(4000):
        u = A @ v
        lam_new = u.max() / v.max()
        u /= u.max()
        if it > 50 and abs(lam_new - lam) < 1e-12 * lam_new:
            lam = lam_new
            v = u
            break
        lam, v = lam_new, u
    # Collatz-Wielandt bracket from the final vector (rigorous for positive v on the support)
    u = A @ v
    pos = v > 1e-300
    ratio = u[pos] / v[pos]
    return lam, float(ratio.min()), float(ratio.max())


if __name__ == "__main__":
    M, p = int(sys.argv[1]), float(sys.argv[2])
    RULES = sys.argv[3]
    t0 = time.time()
    states, rows, cols, isE = build(M)
    n = len(states)
    if len(sys.argv) > 4:
        Xs = [float(sys.argv[4])]
    else:
        Xs = list(np.geomspace(1.0, 1.0 / math.sqrt(p), 41))
    res = []
    for X in Xs:
        lam, lo, hi = growth(n, rows, cols, isE, p, X)
        res.append((hi, X, lam, lo))
    hi, X, lam, lo = min(res)
    # refine X
    xs = np.geomspace(X / 1.12, X * 1.12, 25)
    for X2 in xs:
        lam2, lo2, hi2 = growth(n, rows, cols, isE, p, X2)
        if hi2 < hi:
            hi, X, lam, lo = hi2, X2, lam2, lo2
    print(json.dumps(dict(M=M, p=p, rules=RULES, nstates=n, ntrans=int(len(rows)), X=X, lam=lam, cw_lo=lo, cw_hi=hi,
                          dklp=2 * math.sqrt(p * (1 - p)) * 4.684, sec=round(time.time() - t0, 1))), flush=True)
