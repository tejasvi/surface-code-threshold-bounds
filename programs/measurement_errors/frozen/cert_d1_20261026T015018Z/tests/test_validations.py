"""developer 2 D1 pre-launch validations V2, V3, V4, V6 (template v1 + addendum V6) for src/phwin.py.
V2 translation covariance: for unclipped window classes, decoding block b on D and block b + L e_a on D shifted by
   L e_a gives exactly translated owned edges (axes Y, X, t), bitwise.
V3 independent window-graph construction: a second construction of each window class's graph (explicit Python loops,
   Matching.add_edge / add_boundary_edge in the same canonical edge order: t-edges, X-edges, Y-edges in C order of
   their base, then boundary edges in C order) decodes every window of random syndromes to identical edge arrays.
V4 full-code consistency: a full planar code (rough Y sides with half-edges in every layer, smooth X and t sides),
   stage 1 on every block, block events of rows 2 .. nY-3, equals the sampler patch's events on the same errors.
V6 syndrome-only: E, E' = E xor S (S = random unit squares inside the patch), E'' = E' xor Lam (Lam = a straight
   Y-path from patch side to patch side through the windows): identical C0 (bitwise) and identical flags; long events
   are a function of F = E xor C0 and are reported, not required equal.
usage: python test_validations.py L R p NSIM SEED"""
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.dirname(
    __import__("os").path.abspath(__file__))), "src"))                    # ../src relative to this test
import numpy as np
import pymatching
import phwin

L, R, p, ns, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = np.random.default_rng(seed)
targets = [(bt, bx) for bt in range(5) for bx in range(5)]
P = phwin.Patch(L, R, 5, 5, targets, p)
fails = []


def owned(m, D, w):
    C0 = P.new_c0()
    P.commit(m, D, w, C0)
    return C0


# ---------------- V2
nv2 = 0
nv2bad = 0
byblock = {(bt, bx, by): w for (bt, bx, by), w in zip(P.blocks, P.wins)}
for it in range(ns):
    Ex, Ey, Et = P.sample(rng)
    D = P.boundary(Ex, Ey, Et, P.shape)
    for (b0, b1, axis) in [((2, 2, -1), (2, 2, 0), 2), ((2, 2, 0), (2, 2, 1), 2), ((2, 1, 0), (2, 2, 0), 1),
                           ((2, 2, 0), (2, 3, 0), 1), ((1, 2, 0), (2, 2, 0), 0), ((2, 2, 0), (3, 2, 0), 0)]:
        w0, w1 = byblock[b0], byblock[b1]
        assert w0["key"] == w1["key"]
        m = P.mcache[w0["key"]]
        Dsh = np.roll(D, L, axis=axis)
        c0 = owned(m, D, w0)
        c1 = owned(m, Dsh, w1)
        nv2 += 1
        ok = True
        for a0, a1 in zip(c0, c1):
            if not np.array_equal(np.roll(a0, L, axis=axis), a1):
                ok = False
        if not ok:
            nv2bad += 1
print("V2 translation covariance: %d window pairs, %d mismatches" % (nv2, nv2bad))
if nv2bad:
    fails.append("V2")


# ---------------- V3
def matching_by_loops(shape, cut_lo, cut_hi):
    St, SX, SY = shape
    m = pymatching.Matching()
    def idx(t, x, y):
        return (t * SX + x) * SY + y
    for t in range(St - 1):
        for x in range(SX):
            for y in range(SY):
                m.add_edge(idx(t, x, y), idx(t + 1, x, y), weight=1.0, merge_strategy="disallow")
    for t in range(St):
        for x in range(SX - 1):
            for y in range(SY):
                m.add_edge(idx(t, x, y), idx(t, x + 1, y), weight=1.0, merge_strategy="disallow")
    for t in range(St):
        for x in range(SX):
            for y in range(SY - 1):
                m.add_edge(idx(t, x, y), idx(t, x, y + 1), weight=1.0, merge_strategy="disallow")
    for t in range(St):
        for x in range(SX):
            for y in range(SY):
                c = (t, x, y)
                if any((cut_lo[a] and c[a] == 0) or (cut_hi[a] and c[a] == shape[a] - 1) for a in range(3)):
                    m.add_boundary_edge(idx(t, x, y), weight=1.0, merge_strategy="disallow")
    return m


nv3 = nv3bad = 0
alt = {key: matching_by_loops(*P.classes[key][:3]) for key in P.classes}
for it in range(ns):
    Ex, Ey, Et = P.sample(rng)
    D = P.boundary(Ex, Ey, Et, P.shape)
    for w in P.wins:
        syn = D[w["sl"]].ravel()
        e1 = P.mcache[w["key"]].decode_to_edges_array(syn)
        e2 = alt[w["key"]].decode_to_edges_array(syn)
        nv3 += 1
        if not np.array_equal(e1, e2):
            nv3bad += 1
print("V3 independent window graphs: %d window decodes, %d mismatches" % (nv3, nv3bad))
if nv3bad:
    fails.append("V3")

# ---------------- V4
nY = 6
WT, WX, H = 5 * L, 5 * L, nY * L
fshape = (WT, WX, H)
fwins = []
fm = {}
for bt in range(5):
    for bx in range(5):
        for by in range(nY):
            b0 = np.array([bt * L, bx * L, by * L])
            lo = np.maximum(b0 - R, 0)
            hi = np.minimum(b0 + L + R, np.array(fshape))
            cut_lo = [bool(lo[0] > 0), bool(lo[1] > 0), True]          # Y: cut edges or half-edges, always
            cut_hi = [bool(hi[0] < WT), bool(hi[1] < WX), True]
            key = (tuple(int(z) for z in lo - b0), tuple(int(z) for z in hi - b0), tuple(cut_lo), tuple(cut_hi))
            if key not in fm:
                fm[key] = phwin.window_matching(tuple(int(z) for z in hi - lo), cut_lo, cut_hi)
            sl = tuple(slice(int(lo[a]), int(hi[a])) for a in range(3))
            fwins.append(dict(sl=sl, key=key, shape=tuple(int(z) for z in hi - lo), wlo=lo, blo=b0))
FP = phwin.Patch.__new__(phwin.Patch)                  # helper object for commit/events on the full code
FP.L, FP.R, FP.nX, FP.nT, FP.p = L, R, 5, 5, p
FP.code = (WT, WX)
FP.shape = fshape
FP.org = np.array([0, 0, 0])
nv4 = nv4bad = 0
for it in range(max(1, ns // 2)):
    Ex = rng.random((WT, WX - 1, H)) < p
    Ey = rng.random((WT, WX, H - 1)) < p
    Et = rng.random((WT - 1, WX, H)) < p
    hb = rng.random((WT, WX, 2)) < p                       # half-edges at Y = 0 and Y = H - 1
    D = phwin.Patch.boundary(Ex, Ey, Et, fshape)
    D[:, :, 0] ^= hb[:, :, 0].view(np.uint8)
    D[:, :, H - 1] ^= hb[:, :, 1].view(np.uint8)
    C0 = FP.new_c0()
    for w in fwins:
        FP.commit(fm[w["key"]], D, w, C0)
    for by in range(2, nY - 2):
        # full-code events for row by: reuse Patch.events with the row's frame (targets in row 0 of a shifted frame)
        FP.org = np.array([0, 0, -by * L])
        FP.targets = targets
        evF = FP.events(Ex, Ey, Et, D, *C0)
        FP.org = np.array([0, 0, 0])
        # sampler patch on the same errors (slice of the full code)
        off = P.org + np.array([0, 0, by * L])
        sh = P.shape
        sx = Ex[off[0]:off[0] + sh[0], off[1]:off[1] + sh[1] - 1, off[2]:off[2] + sh[2]]
        sy = Ey[off[0]:off[0] + sh[0], off[1]:off[1] + sh[1], off[2]:off[2] + sh[2] - 1]
        st = Et[off[0]:off[0] + sh[0] - 1, off[1]:off[1] + sh[1], off[2]:off[2] + sh[2]]
        DS = P.boundary(sx, sy, st, sh)
        evS = P.events(sx, sy, st, DS, *P.stage1(DS))
        for t in targets:
            nv4 += 1
            if evF[t] != evS[t]:
                nv4bad += 1
print("V4 full code vs sampler: %d block events, %d mismatches" % (nv4, nv4bad))
if nv4bad:
    fails.append("V4")

# ---------------- V6
nv6 = nv6c0 = nv6fl = nv6lg = 0
St, SX, SY = P.shape
for it in range(ns):
    Ex, Ey, Et = P.sample(rng)
    D = P.boundary(Ex, Ey, Et, P.shape)
    C0 = P.stage1(D)
    ev = P.events(Ex, Ey, Et, D, *C0)
    E2 = [Ex.copy(), Ey.copy(), Et.copy()]
    for _ in range(2000):                                  # random unit squares
        plane = rng.integers(3)
        t, x, y = rng.integers(0, St - 1), rng.integers(0, SX - 1), rng.integers(0, SY - 1)
        if plane == 0:      # t-X square at (t, x, y)
            E2[2][t, x, y] ^= True; E2[2][t, x + 1, y] ^= True; E2[0][t, x, y] ^= True; E2[0][t + 1, x, y] ^= True
        elif plane == 1:    # t-Y square
            E2[2][t, x, y] ^= True; E2[2][t, x, y + 1] ^= True; E2[1][t, x, y] ^= True; E2[1][t + 1, x, y] ^= True
        else:               # X-Y square
            E2[0][t, x, y] ^= True; E2[0][t, x, y + 1] ^= True; E2[1][t, x, y] ^= True; E2[1][t, x + 1, y] ^= True
    E3 = [E2[0].copy(), E2[1].copy(), E2[2].copy()]
    tt, xx = rng.integers(0, St), rng.integers(0, SX)
    E3[1][tt, xx, :] ^= True                               # straight Y path across the whole patch
    for EE in (E2, E3):
        DD = P.boundary(EE[0], EE[1], EE[2], P.shape)
        inside = np.zeros(P.shape, bool)
        for w in P.wins:
            inside[w["sl"]] = True
        assert np.array_equal(DD[inside], D[inside])
        CC = P.stage1(DD)
        nv6 += 1
        if not all(np.array_equal(a, b) for a, b in zip(C0, CC)):
            nv6c0 += 1
        ev2 = P.events(EE[0], EE[1], EE[2], DD, *CC)
        nv6fl += sum(ev[t][0] != ev2[t][0] for t in targets)
        nv6lg += sum(ev[t][1] != ev2[t][1] for t in targets)
print("V6 syndrome-only: %d decodes, C0 mismatches %d, flag mismatches %d, long differences %d (allowed)" % (
    nv6, nv6c0, nv6fl, nv6lg))
if nv6c0 or nv6fl:
    fails.append("V6")
print("VERDICT:", "ALL PASS" if not fails else "FAIL %s" % fails)
