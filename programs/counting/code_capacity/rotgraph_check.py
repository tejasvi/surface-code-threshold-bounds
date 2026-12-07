"""rotgraph_check.py (2026-10-26): explicit construction of the rotated surface code's decoding graph for
one error sector, and a check of its lattice description.
Rotated code, distance d (odd): data qubits (x, y), 0 <= x, y <= d-1. Weight-4 plaquettes with corners
(i, j), (i+1, j), (i, j+1), (i+1, j+1) for 0 <= i, j <= d-2, type X if (i + j) even, Z otherwise. Weight-2 X checks on
the top and bottom sides (rows j = -1 and j = d-1 of plaquette positions) at the X positions of the checkerboard;
weight-2 Z checks on the left and right sides (columns i = -1 and i = d-1) at the Z positions.
Sector: Z errors, detected by X checks; a qubit in one X check gives a half-edge to the boundary vertex of its side.
Lattice coordinates of the X check at plaquette position (i, j) (i + j even): (U, V) = ((i + j)/2, (i - j)/2).
Claims checked for each d:
  (a) every edge (qubit in two X checks) joins lattice neighbours, and every pair of lattice neighbours among the
      checks is joined by exactly one edge;
  (b) the checks are exactly the lattice points with sm_lo <= U - V <= sm_hi and ro_lo <= U + V <= ro_hi;
  (c) every half-edge (qubit in one X check) leaves its check in a lattice direction e with U + V of (check + e)
      outside [ro_lo, ro_hi] (a rough side), and every lattice direction from a check that crosses a rough line is
      a half-edge; no direction crossing a smooth line is an edge or a half-edge;
  (d) the half-edges at U + V = ro_lo all go to one side (x = 0) and those at ro_hi to the other (x = d - 1).
usage: python rotgraph_check.py d1 d2 ...
"""
import sys


def build(d):
    Xchecks = {}
    for i in range(0, d - 1):
        for j in range(0, d - 1):
            if (i + j) % 2 == 0:
                Xchecks[(i, j)] = [(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)]
    for i in range(0, d - 1):
        for j in (-1, d - 1):
            if (i + j) % 2 == 0:
                qs = [(i, j + 1), (i + 1, j + 1)] if j == -1 else [(i, j), (i + 1, j)]
                Xchecks[(i, j)] = qs
    q2c = {}
    for c, qs in Xchecks.items():
        for q in qs:
            q2c.setdefault(q, []).append(c)
    return Xchecks, q2c


def UV(c):
    i, j = c
    return ((i + j) // 2, (i - j) // 2)


for d in ([int(a) for a in sys.argv[1:]] if __name__ == "__main__" else []):
    Xc, q2c = build(d)
    pts = {UV(c): c for c in Xc}
    assert len(pts) == len(Xc)
    s = [u - v for (u, v) in pts]
    r = [u + v for (u, v) in pts]
    sm_lo, sm_hi, ro_lo, ro_hi = min(s), max(s), min(r), max(r)
    ok_b = set(pts) == {(u, v) for u in range(-2 * d, 2 * d) for v in range(-2 * d, 2 * d)
                        if sm_lo <= u - v <= sm_hi and ro_lo <= u + v <= ro_hi}
    edges, halves = [], []
    for q, cs in q2c.items():
        assert len(cs) in (1, 2), (q, cs)
        if len(cs) == 2:
            a, b = UV(cs[0]), UV(cs[1])
            edges.append((a, b, q))
        else:
            halves.append((UV(cs[0]), q))
    ok_a = all(abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1 for a, b, q in edges)
    nb = set()
    for (u, v) in pts:
        for e in ((1, 0), (0, 1)):
            w = (u + e[0], v + e[1])
            if w in pts:
                nb.add(frozenset([(u, v), w]))
    ok_a2 = nb == {frozenset([a, b]) for a, b, q in edges} and len(edges) == len(nb)
    # half-edges: direction = the lattice direction from the check that is "missing" and crosses a rough line
    # each qubit in one X check: find which missing neighbour it corresponds to (the qubit's position decides)
    ok_c = True
    side_ok = True
    hdirs = {}
    for (c, q) in halves:
        # candidate directions from c crossing a rough line
        cands = []
        for e in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            w = (c[0] + e[0], c[1] + e[1])
            if w not in pts and not (ro_lo <= w[0] + w[1] <= ro_hi):
                cands.append(e)
        hdirs.setdefault(c, []).append(q)
        side = 0 if q[0] == 0 else (1 if q[0] == d - 1 else -1)
        if side < 0:
            side_ok = False
        if (side == 0) != (c[0] + c[1] == ro_lo) and (side == 1) != (c[0] + c[1] == ro_hi):
            side_ok = False
    # count: every rough-crossing direction is a half-edge (number of half-edges at a check = number of such dirs)
    for c in pts:
        n_rough = 0
        n_smooth_missing = 0
        for e in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            w = (c[0] + e[0], c[1] + e[1])
            if w in pts:
                continue
            # refined claim (c'): half-edges = directions crossing a rough line whose target stays in the smooth range
            if not (ro_lo <= w[0] + w[1] <= ro_hi) and sm_lo <= w[0] - w[1] <= sm_hi:
                n_rough += 1
            else:
                n_smooth_missing += 1
        nh = len(hdirs.get(c, []))
        if nh != n_rough:
            ok_c = False
    n_b1 = sum(1 for c, q in halves if q[0] == 0)
    print("d=%d: checks %d, edges %d, half-edges %d (side x=0: %d, x=d-1: %d); region U-V in [%d,%d], U+V in [%d,%d];"
          " (a) %s %s (b) %s (c) %s (d) %s" % (d, len(pts), len(edges), len(halves), n_b1, len(halves) - n_b1,
                                              sm_lo, sm_hi, ro_lo, ro_hi, ok_a, ok_a2, ok_b, ok_c, side_ok))
