"""REDACTED_NAME fastbuild check: build REDACTED_NAME's S3p (snapshot code, certificate mode) with the original code, then with
fastbuild's vectorised replacements, and compare every field: plain windows (vx, vy, nn, fids, nv), S3' specs (H as
CSC arrays, fids, midx, mmul, band, inner/cut maps, cmp, cmw, origins) and every RectKW attribute (Phi as CSR arrays),
values AND dtypes; then one post3 sample with both (same seed) must give identical committed corrections.
python test_fastbuild.py SNAPDIR L1,L2,... btypes(comma)"""
import sys, os, time
snap = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, snap)
os.environ["S3P_NO_MWPM"] = "1"
import numpy as np
import scipy.sparse as sp
import wdcore, post_window, post_s3, dual_rect, nd_kw          # noqa: E401
import post3
import fastbuild, nd_kw_c
post3.nd_marginals = nd_kw_c.nd_marginals
PC = time.perf_counter


def same(a, b):
    if sp.issparse(a):
        a, b = a.tocsc() if a.format == "csc" else a, b.tocsc() if b.format == "csc" else b
        return (a.format == b.format and a.shape == b.shape and a.dtype == b.dtype and np.array_equal(a.indptr, b.indptr)
                and np.array_equal(a.indices, b.indices) and np.array_equal(a.data, b.data))
    if isinstance(a, np.ndarray):
        return isinstance(b, np.ndarray) and a.dtype == b.dtype and a.shape == b.shape and np.array_equal(a, b)
    return type(a) == type(b) and a == b


def build(L, bt):
    t0 = PC()
    P = post3.S3p(L, L - 1, L - 1, L, 0.100, bt)
    for w in P.windows.values():
        w["pm"] = None
    P._pm_cache.clear()
    return P, PC() - t0


Ls = [int(x) for x in sys.argv[2].split(",")]; bts = sys.argv[3].split(",")
orig = {}
for L in Ls:
    for bt in bts:
        orig[(L, bt)] = build(L, bt)
fastbuild.apply(dual_rect, wdcore, post3)
allok = True
for L in Ls:
    for bt in bts:
        Po, to = orig[(L, bt)]
        Pf, tf = build(L, bt)
        bad = []
        for k in Po.windows:
            for f in ("vx", "vy", "nn", "fids", "nv"):
                if not same(Po.windows[k][f], Pf.windows[k][f]):
                    bad.append(f"win{k}.{f}")
        for k in Po.spec:
            for f, v in Po.spec[k].items():
                if f == "kw":
                    continue
                if not same(v, Pf.spec[k][f]):
                    bad.append(f"spec{k}.{f}")
        for s in Po.kwcache:
            ko, kf = Po.kwcache[s], Pf.kwcache[s]
            for f, v in vars(ko).items():
                if f.startswith("_nd"):
                    continue
                if not same(v, getattr(kf, f, None)):
                    bad.append(f"kw{s}.{f}")
        rng1, rng2 = np.random.default_rng(77), np.random.default_rng(77)
        E1 = Po.sample_errors(rng1, 0.1); E2 = Pf.sample_errors(rng2, 0.1)
        C1, _ = Po.committed_pw(E1, Po.syndrome(E1)); C2, _ = Pf.committed_pw(E2, Pf.syndrome(E2))
        okc = np.array_equal(C1, C2)
        ok = not bad and okc
        allok &= ok
        print(f"L={L} {bt}: build orig {to:.2f} s, fast {tf:.2f} s ({to / tf:.1f}x); fields identical {not bad} "
              f"{bad[:6]}; committed sample identical {okc}", flush=True)
print("ALL IDENTICAL" if allok else "MISMATCH")
