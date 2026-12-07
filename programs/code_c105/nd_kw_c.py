"""REDACTED_NAME nd_kw_c, tier T1 (bitwise identical): nd_kw_fast with its numeric phase (real gauge) run by libndkw.so
(ndkw.c), which makes the same BLAS/LAPACK calls as numpy (scipy_cblas_dgemm64_ for every matmul, scipy_dgesv_64_ for
every np.linalg.inv, through numpy's own already-loaded OpenBLAS) and the same elementwise operations, node by node in
the same order; only the per-node Python/numpy overhead is removed.
Memory: the setup (nd_kw_fast._prepare) is flattened into one compact plan (int32 index arrays) cached on the RectKW
as kw._ndc[leafcells], and nd_kw_fast's per-node Python structure is then dropped.
Real gauge with want_logdet=False only (post3's call); anything else is delegated to nd_kw_fast (identical results).
API as nd_kw: nd_marginals(kw, te, leafcells=32, want_logdet=True, real=False)."""
import os, glob, ctypes
import numpy as np
import nd_kw_fast as base

_HERE = os.path.dirname(os.path.abspath(__file__))
_lib = ctypes.CDLL(os.path.join(_HERE, "libndkw.so"))
_ob_path = glob.glob(os.path.join(os.path.dirname(np.__file__), os.pardir, "numpy.libs", "libscipy_openblas64_*.so"))
assert len(_ob_path) == 1, _ob_path
_ob = ctypes.CDLL(os.path.abspath(_ob_path[0]), mode=os.RTLD_NOLOAD | os.RTLD_GLOBAL)   # numpy's loaded instance
_DGEMM = ctypes.cast(_ob.scipy_cblas_dgemm64_, ctypes.c_void_p).value
_DGESV = ctypes.cast(_ob.scipy_dgesv_64_, ctypes.c_void_p).value
_P = ctypes.c_void_p
_lib.nd_numeric.restype = ctypes.c_int64
_lib.nd_numeric.argtypes = [ctypes.c_int64] + [_P] * 18


def _plan(kw, leafcells):
    cache = getattr(kw, "_ndc", None)
    if cache is None:
        cache = kw._ndc = {}
    if leafcells in cache:
        return cache[leafcells]
    sym = base._prepare(kw, leafcells)
    nodes = sym["nodes"]; Nn = len(nodes)
    ix = {id(nd): i for i, nd in enumerate(nodes)}
    n = np.array([len(nd.idx) for nd in nodes], np.int64)
    f = np.array([nd.nf for nd in nodes], np.int64)
    ch = np.full(2 * Nn, -1, np.int64); par = np.full(Nn, -1, np.int64)
    for i, nd in enumerate(nodes):
        for s, c in enumerate(nd.children):
            ch[2 * i + s] = ix[id(c)]
        if nd.parent is not None:
            par[i] = ix[id(nd.parent)]

    def cat(arrs):
        off = np.zeros(len(arrs) + 1, np.int64)
        off[1:] = np.cumsum([len(a) for a in arrs])
        v = np.concatenate(arrs) if arrs else np.zeros(0, np.int64)
        assert v.size == 0 or (v.min() >= 0 and v.max() < 2 ** 31)
        return off, v.astype(np.int32)

    dg_off, fl_diag = cat([nd.fl_diag for nd in nodes])
    od_off, fl_od = cat([nd.fl_od for nd in nodes])
    _, e_od = cat([nd.e_od for nd in nodes])
    up_off, upos = cat([nd.upos_in_parent if nd.parent is not None else np.zeros(0, np.int64) for nd in nodes])
    pid, ppos = [], []
    for nd in nodes:
        if nd.children:
            pid.append(np.zeros(0, np.int64)); ppos.append(np.zeros(0, np.int64))
        else:
            sel = sym["pair_sel"][nd.leaf]
            pid.append(sel); ppos.append(sym["pair_e"][sel] * len(nd.idx) + sym["pair_d"][sel])
    lf_off, pair_id = cat(pid)
    _, pair_pos = cat(ppos)
    plan = dict(Nn=Nn, arrs=[np.ascontiguousarray(a) for a in (n, f, ch, par, dg_off, fl_diag, od_off, fl_od, e_od)],
                tail=[np.ascontiguousarray(a) for a in (up_off, upos, lf_off, pair_id, pair_pos)])
    cache[leafcells] = plan
    del kw._ndf[leafcells]                 # the Python structure is not needed by the C path (rebuilt on demand)
    return plan


def nd_marginals(kw, te, leafcells=32, want_logdet=True, real=False):
    if not real or want_logdet:
        return base.nd_marginals(kw, te, leafcells, want_logdet=want_logdet, real=real)
    plan = _plan(kw, leafcells)
    tdir = np.repeat(np.asarray(te, float), 2)
    phs = kw.ph_real
    offv = np.ascontiguousarray(-tdir[kw.rows] * phs)                # A[d, e'] = -t_d ph(d, e')
    vals = np.empty(len(kw.rows), np.float64)
    a = plan["arrs"]; t = plan["tail"]
    ptr = lambda x: x.ctypes.data_as(_P)
    rc = _lib.nd_numeric(plan["Nn"], *[ptr(x) for x in a], ptr(offv), *[ptr(x) for x in t], ptr(vals),
                         _P(_DGEMM), _P(_DGESV))
    if rc == -2:
        raise np.linalg.LinAlgError("Singular matrix")
    if rc != 0:
        raise MemoryError(f"nd_numeric rc={rc}")
    dg = np.zeros(kw.N, np.float64)
    np.add.at(dg, kw.rows, phs * vals)
    g = -0.5 * (dg[0::2] + dg[1::2])
    t_ = np.asarray(te, float)
    corr = t_ + (1 - t_ * t_) * g.real
    return 0.5 * (1 - corr), float(np.max(np.abs(g.imag))), 0.5 * (0.0 + 0.0j)
