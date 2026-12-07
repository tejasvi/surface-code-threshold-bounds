"""developer 2 D1: V2, V4, V6 re-run at R = L - 1 (copy of the frozen tests/test_validations.py 413eb9ff with V3 removed,
phwin imported from this directory (copy of the frozen src/phwin.py 2c67d624), section timings printed; env VTESTS selects
the tests to run (default V2,V4,V6), to split them over processes for memory). No other change.
usage: python test_validations_rl1.py L R p NSIM SEED"""
import time
T0 = time.time()
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))   # phwin.py next to this file
import numpy as np
import pymatching
import phwin

L, R, p, ns, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = np.random.default_rng(seed)
targets = [(bt, bx) for bt in range(5) for bx in range(5)]
P = phwin.Patch(L, R, 5, 5, targets, p)
fails = []
VT = __import__("os").environ.get("VTESTS", "V2,V4,V6").split(",")
print("tests:", VT, flush=True)


def owned(m, D, w):
    C0 = P.new_c0()
    P.commit(m, D, w, C0)
    return C0


if "V2" in VT:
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
    print("  V2 done at %.0f s" % (time.time() - T0), flush=True)
    if nv2bad:
        fails.append("V2")


if "V4" in VT:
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
    print("  V4 done at %.0f s" % (time.time() - T0), flush=True)
    if nv4bad:
        fails.append("V4")

if "V6" in VT:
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
    print("  V6 done at %.0f s" % (time.time() - T0), flush=True)
print("VERDICT:", "ALL PASS" if not fails else "FAIL %s" % fails)
