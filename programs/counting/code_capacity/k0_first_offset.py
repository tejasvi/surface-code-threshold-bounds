"""k0_first_offset.py (2026-10-26): independent recomputation of the toric start constant in the form of the
Lean statements: K_tor = (w_E + w_C) * max_o S(o) / min H, where S(o) is the sum of w(s) H over the states whose FIRST
point has seam offset o (near states with their own potential, far states with the bulk potential).
Seam certificate layout (tm2d_seam): H = [near (nn) | right interface (nb) | left interface (nb) | bulk (nb)];
near_keys: uint64, bits 2k..2k+1 = step k (0 +x, 1 -x, 2 +y, 3 -y), bit 32+k = label k (1 = C), bits 48.. = head
offset + 1024; bulk_states: text lines "steps labels" (digits 0-3, letters E/C). Floating point (a cross-check only).
usage: python k0_first_offset.py PREFIX P_NUM P_DEN X_NUM X_DEN
"""
import sys, json
import numpy as np

pre = sys.argv[1]
pn, pd, xn, xd = (int(z) for z in sys.argv[2:6])
p, X = pn / pd, xn / xd
wE, wC = p * X, (1 - p) / X
meta = json.load(open(pre + ".json"))
M, HC = int(meta["M"]), int(meta["HC"])
K = M - 1
keys = np.memmap(pre + ".near_keys", dtype="<u8", mode="r")
H = np.memmap(pre + ".seam_H", dtype="<i8", mode="r")
nn = len(keys)
bulk = [l.split() for l in open(pre + ".bulk_states")]
nb = len(bulk)
assert len(H) == nn + 3 * nb, (len(H), nn, nb)
wpow = np.array([wE ** (K - c) * wC ** c for c in range(K + 1)])
OFF = 64                                   # first offsets range within [-OFF, OFF)
near_sum = np.zeros(2 * OFF)
CH = 8_000_000
for a in range(0, nn, CH):
    k = np.asarray(keys[a:a + CH])
    dx = np.zeros(len(k), dtype=np.int64)
    c = np.zeros(len(k), dtype=np.int64)
    for j in range(K):
        s = (k >> np.uint64(2 * j)) & np.uint64(3)
        dx += (s == 0).astype(np.int64) - (s == 1).astype(np.int64)
        c += ((k >> np.uint64(32 + j)) & np.uint64(1)).astype(np.int64)
    ohead = ((k >> np.uint64(48)) & np.uint64(0xFFFF)).astype(np.int64) - 1024
    assert ohead.min() >= -HC and ohead.max() <= HC - 1
    ofirst = ohead - dx
    e = min(a + CH, nn)
    near_sum += np.bincount(ofirst + OFF, weights=wpow[c] * np.asarray(H[a:e], dtype=np.float64), minlength=2 * OFF)
Hb = np.asarray(H[nn + 2 * nb: nn + 3 * nb], dtype=np.float64)
assert np.array_equal(np.asarray(H[nn: nn + nb]), np.asarray(H[nn + 2 * nb: nn + 3 * nb]))
assert np.array_equal(np.asarray(H[nn + nb: nn + 2 * nb]), np.asarray(H[nn + 2 * nb: nn + 3 * nb]))
Tdx = {}
for b, (st, lab) in enumerate(bulk):
    d = st.count("0") - st.count("1")
    Tdx[d] = Tdx.get(d, 0.0) + wpow[lab.count("C")] * Hb[b]
Hmin = int(H.min())
S = {}
for o in range(-OFF + 1, OFF - 1):
    far = sum(t for d, t in Tdx.items() if not (-HC <= o + d <= HC - 1))
    S[o] = near_sum[o + OFF] + far
far_only = sum(Tdx.values())
best_o = max(S, key=S.get)
Smax = max(max(S.values()), far_only)
out = dict(prefix=pre, M=M, HC=HC, near=nn, bulk=nb, H_min=Hmin, json_H_min=int(meta["H_min"]), best_first_offset=best_o,
           S_max=Smax, S_far=far_only, K_tor=(wE + wC) * Smax / Hmin,
           K_tor_far_offsets=(wE + wC) * far_only / Hmin)
print(json.dumps(out), flush=True)
