"""(generic R: post3r.S3pR, types bulk, L0..LK, R0..RK) V6 exactly as in REDACTED_NAME's PREREG_PW_S3_TEMPLATE_v1_ADDENDUM_V6 (REDACTED_SHA): S3' stage 1 must be a function of the
syndrome alone.  For each block type and each sample E (patch errors):
  E'   = E xor S        S = a random sum of plaquette boundaries whose four corners lie in the union of the windows of
                        N_1(c) (so D' = D on every window);
  E''  = E xor S xor Lam  Lam = a relative cycle through the windows (a vertical path along a window column from the
                        bottom margin row to the top margin row of the patch: its two endpoints lie outside every window);
  Ecan = the canonical defect-to-boundary chain of D (each defect in a non-margin row joined by a straight vertical path
                        to the nearer margin row; built from D alone).
All four are decoded by the registered program.  Required: the stage-1 output edge sets of all windows bitwise identical
(and the PyMatching weight vectors, and the flag/nres block events, which depend on D and C_0 only).  The long/reach
events depend on F = E xor C_0, i.e. on E itself, so they are reported, not required.
python v6_gauge.py q L R Rm mband nsamp_per_type seed [types]"""
import sys, os
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from post3r import S3pR as S3p

q, L, R, Rm, mb, ns, seed = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7])
import math
K = math.ceil((R + 1) / L)
types = sys.argv[8].split(",") if len(sys.argv) > 8 else ["bulk"] + [f"{sd}{k}" for sd in "LR" for k in range(K + 1)]
rng = np.random.default_rng(seed)


def decode(P, E):
    D = P.syndrome(E)
    C, _ = P.committed_pw(E, D)
    ev = P.events(E, C)
    return ({k: v.copy() for k, v in P.last_w.items()}, {k: np.array(v) for k, v in P.last_outs.items()}, ev)


tot = {"out": 0, "w": 0, "flag": 0, "long_diff": 0, "n": 0}
for bt in types:
    P = S3p(L, R, Rm, mb, q, bt)
    nxp, nyp = P.nxp, P.nyp
    inwin = np.zeros((nxp, nyp), bool)
    for (a, b), w in P.windows.items():
        inwin[w["vx"], w["vy"]] = True
    assert not inwin[:, 0].any() and not inwin[:, nyp - 1].any(), "margin rows must lie outside every window"
    plaq = [(x, y) for x in range(nxp - 1) for y in range(nyp - 1)
            if inwin[x, y] and inwin[x + 1, y] and inwin[x, y + 1] and inwin[x + 1, y + 1]]
    wcols = sorted(set(np.nonzero(inwin.any(axis=1))[0].tolist()))
    for t in range(ns):
        E = P.sample_errors(rng, q)
        w0, o0, ev0 = decode(P, E)
        S = np.zeros(P.m, np.uint8)
        for j in rng.choice(len(plaq), int(rng.integers(20, 300)), replace=False):
            x, y = plaq[j]
            for k in (P.hidx[x, y], P.hidx[x, y + 1], P.vidx[x, y], P.vidx[x + 1, y]):
                S[k] ^= 1
        x0 = int(rng.choice(wcols))
        Lam = np.zeros(P.m, np.uint8)
        Lam[P.vidx[x0, 0:nyp - 1]] = 1
        D = P.syndrome(E)
        Ecan = np.zeros(P.m, np.uint8)
        for x, y in zip(*np.nonzero(D)):
            if 0 < y < nyp - 1:
                if y < nyp // 2:
                    Ecan[P.vidx[x, 0:y]] ^= 1
                else:
                    Ecan[P.vidx[x, y:nyp - 1]] ^= 1
        for name, E2 in (("E'", E ^ S), ("E''", E ^ S ^ Lam), ("Ecan", Ecan)):
            D2 = P.syndrome(E2)
            assert np.array_equal(D2[inwin], D[inwin]), f"{name} changed the syndrome inside a window"
            w2, o2, ev2 = decode(P, E2)
            out_ok = all(np.array_equal(o0[k], o2[k]) for k in o0)
            w_ok = all(np.array_equal(w0[k], w2[k]) for k in w0)
            fl_ok = (ev0["flag"], ev0["nres"]) == (ev2["flag"], ev2["nres"])
            tot["n"] += 1; tot["out"] += not out_ok; tot["w"] += not w_ok; tot["flag"] += not fl_ok
            tot["long_diff"] += (ev0["long"], ev0["reach"]) != (ev2["long"], ev2["reach"])
            if not (out_ok and w_ok and fl_ok):
                print("MISMATCH", bt, t, name, out_ok, w_ok, fl_ok)
    print(bt, "done", dict(tot), flush=True)
print(f"V6 q={q} L={L} R={R} Rm={Rm} mband={mb} types={types} samples/type={ns}: {tot['n']} decodes compared; "
      f"output mismatches {tot['out']}, weight mismatches {tot['w']}, flag/nres mismatches {tot['flag']}; "
      f"long/reach differences (E-dependent, informational) {tot['long_diff']}")
