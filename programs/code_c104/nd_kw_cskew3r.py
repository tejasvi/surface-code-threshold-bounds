"""REDACTED_NAME nd_kw_cskew3, tier T2 (deterministic, numerically validated, NOT bitwise equal to nd_kw): v4 of the C
skew-symmetric (Kasteleyn-form) engine, libndkw_skew3.so (ndkw_skew3.c).  Same elimination tree as nd_kw_fast
(leaves of 16 cells), but each node's U is re-ordered by position in its parent's front, so that children's positions
are ascending and every front, Schur complement and Z block can be handled through its upper triangle with row-wise
gathers (see ndkw_skew3.c).  K = Sigma J A' T with the signs of nd_kw_skew._sigma.  The plan is a compact int32 array
set cached as kw._ndcs3[leafcells]; nd_kw_fast's Python structure is dropped after flattening.
API as nd_kw: nd_marginals(kw, te, leafcells=16, want_logdet=False, real=True) -> (P(z_e = 1), 0.0, 0j).
REDACTED_NAME nd_kw_cskew3r: nd_kw_cskew3 (REDACTED_SHA) on libndkw_skew3r.so (ndkw_skew3r.c), which also returns K^{-1}[a, a^1].
P is computed by the same lines as before.  Added: the residual r_d = (A X)_dd - 1 of A = I - Lambda, X = A^{-1}, for
every directed edge d.  K = Sigma J A T gives X = T K^{-1} Sigma J, so X_dd = t_d sigma_{d^1} K^{-1}[d, d^1], and
(Lambda X)_dd = t_d dg_d.  nd_marginals_resid(kw, te, leafcells) -> (P, r); nd_marginals also appends max |r_d| to RMAX.
The plan is cached as kw._ndcs3r[leafcells], apart from nd_kw_cskew3's.
REDACTED_NAME code_r2m (memory reduction C): the plan's sign arrays sig (sigma_a) and post (the leaf orientation sign times
sigma_{d^1}) hold only +-1 and are stored as int8 instead of float64; every use multiplies them into a float64 array,
where an int8 +-1 converts to exactly +-1.0, so every product and every output bit is unchanged.
Merged with REDACTED_NAME's item-5 revision (kopt/dropin, 2026-11-06): libndkw_skew3r.so built from the item-5 ndkw_skew3r.c
(here with REDACTED_NAME's D+E storage draft), and dg summed by np.bincount instead of np.add.at (both add the weights of each
bin sequentially in input order, from 0.0); P, r and RMAX are meant to be bit-identical to code_r2's."""
import os, glob, ctypes
import numpy as np
import nd_kw_fast as base
import nd_kw_skew as sk

_HERE = os.path.dirname(os.path.abspath(__file__))
_lib = ctypes.CDLL(os.path.join(_HERE, os.environ.get("PWB_SKEW3R_LIB", "libndkw_skew3r.so")))
_ob_path = glob.glob(os.path.join(os.path.dirname(np.__file__), os.pardir, "numpy.libs", "libscipy_openblas64_*.so"))
assert len(_ob_path) == 1, _ob_path
_ob = ctypes.CDLL(os.path.abspath(_ob_path[0]), mode=os.RTLD_NOLOAD | os.RTLD_GLOBAL)
_DGEMM = ctypes.cast(_ob.scipy_cblas_dgemm64_, ctypes.c_void_p).value
_GETRF = ctypes.cast(_ob.scipy_dgetrf_64_, ctypes.c_void_p).value
_GETRI = ctypes.cast(_ob.scipy_dgetri_64_, ctypes.c_void_p).value
_P = ctypes.c_void_p
_lib.nd_skew3r.restype = ctypes.c_int64
_lib.nd_skew3r.argtypes = [ctypes.c_int64] + [_P] * 22
_lib.ndkw_skew3r_params.restype = None
_lib.ndkw_skew3r_params.argtypes = [ctypes.c_int64, ctypes.c_int64, ctypes.c_int64]
BLOCK_MIN, NBLK, FSMALL = 192, 8, 96
RMAX = []


def set_params(block_min=None, nblk=None, fsmall=None):
    global BLOCK_MIN, NBLK, FSMALL
    BLOCK_MIN = BLOCK_MIN if block_min is None else block_min
    NBLK = NBLK if nblk is None else nblk
    FSMALL = FSMALL if fsmall is None else fsmall
    _lib.ndkw_skew3r_params(BLOCK_MIN, NBLK, FSMALL)


set_params()


def _pm1_int8(x):
    """a float array of +-1.0 as int8 (code_r2m C); refuses any other value"""
    assert np.all(np.abs(x) == 1.0), "sign array with a value other than +-1"
    return x.astype(np.int8)


def _plan(kw, leafcells):
    cache = getattr(kw, "_ndcs3r", None)
    if cache is None:
        cache = kw._ndcs3r = {}
    if leafcells in cache:
        return cache[leafcells]
    sym = base._prepare(kw, leafcells)
    nodes = sym["nodes"]; Nn = len(nodes); N = kw.N
    node_of = sym["node_of"]
    sig = sk._sigma(kw, sym)
    ix = {id(nd): i for i, nd in enumerate(nodes)}
    # front orders: F as in nd_kw_fast, U sorted by position in the parent's (new) front; parents before children
    idx = [None] * Nn
    root = sym["root"]
    idx[ix[id(root)]] = np.concatenate([root.F, root.U]).astype(np.int64)
    pos = np.full(N, -1, np.int64)
    upos = [np.zeros(0, np.int64)] * Nn
    for nd in reversed(nodes):                             # reversed post-order: every parent before its children
        i = ix[id(nd)]
        pos[idx[i]] = np.arange(len(idx[i]))
        for ch in nd.children:
            pu = pos[ch.U]
            assert np.all(pu >= 0)
            o = np.argsort(pu, kind="stable")
            j = ix[id(ch)]
            idx[j] = np.concatenate([ch.F, ch.U[o]]).astype(np.int64)
            upos[j] = pu[o]
        pos[idx[i]] = -1
    n = np.array([len(x) for x in idx], np.int64)
    f = np.array([nd.nf for nd in nodes], np.int64)
    ch_ = np.full(2 * Nn, -1, np.int64); par = np.full(Nn, -1, np.int64)
    for i, nd in enumerate(nodes):
        for j, c in enumerate(nd.children):
            ch_[2 * i + j] = ix[id(c)]
        if nd.parent is not None:
            par[i] = ix[id(nd.parent)]
    # K entries (a, a^1) and (d^1, e'), each assigned to the earlier of its two variables' nodes; keep r < c only
    ar = np.arange(N)
    er = np.concatenate([ar, kw.rows ^ 1]); ec = np.concatenate([ar ^ 1, kw.cols])
    eid = np.concatenate([-1 - ar, np.arange(len(kw.rows))])
    owner = np.minimum(node_of[er], node_of[ec])
    order = np.argsort(owner, kind="stable")
    bnd = np.searchsorted(owner[order], np.arange(Nn + 1))
    flI_l, aI_l, flS_l, kS_l = [], [], [], []
    for k in range(Nn):
        nk = n[k]
        pos[idx[k]] = np.arange(nk)
        sel = order[bnd[k]:bnd[k + 1]]
        r, c = pos[er[sel]], pos[ec[sel]]
        assert np.all(r >= 0) and np.all(c >= 0), "K entry outside its front"
        up = r < c
        r, c, e = r[up], c[up], eid[sel][up]
        idg = e < 0
        flI_l.append(r[idg] * nk + c[idg]); aI_l.append(-1 - e[idg])
        flS_l.append(r[~idg] * nk + c[~idg]); kS_l.append(e[~idg])
        pos[idx[k]] = -1
    # leaf positions of (e', d^1) for every successor pair, as the upper-triangle element and its sign
    pid, ppos = [], []
    sign = np.zeros(len(kw.rows))
    for nd in nodes:
        k = ix[id(nd)]
        if nd.children:
            pid.append(np.zeros(0, np.int64)); ppos.append(np.zeros(0, np.int64))
            continue
        sel = sym["pair_sel"][nd.leaf]
        pos[idx[k]] = np.arange(n[k])
        a, b = pos[kw.cols[sel]], pos[kw.rows[sel] ^ 1]
        assert np.all(a >= 0) and np.all(b >= 0) and np.all(a != b)
        pos[idx[k]] = -1
        pid.append(sel); ppos.append(np.minimum(a, b) * n[k] + np.maximum(a, b))
        sign[sel] = np.where(a < b, 1.0, -1.0)
    assert np.all(sign != 0)

    def cat(arrs):
        off = np.zeros(len(arrs) + 1, np.int64)
        off[1:] = np.cumsum([len(x) for x in arrs])
        v = np.concatenate(arrs) if arrs else np.zeros(0, np.int64)
        assert v.size == 0 or (v.min() >= 0 and v.max() < 2 ** 31)
        return off, v.astype(np.int32)

    kI_off, flI = cat(flI_l); _, aI = cat(aI_l)
    kS_off, flS = cat(flS_l); _, kS = cat(kS_l)
    up_off, upos_a = cat(upos)
    lf_off, pair_id = cat(pid)
    _, pair_pos = cat(ppos)
    plan = dict(Nn=Nn, head=[np.ascontiguousarray(x) for x in (n, f, ch_, par, kI_off, flI, aI, kS_off, flS, kS)],
                tail=[np.ascontiguousarray(x) for x in (up_off, upos_a, lf_off, pair_id, pair_pos)],
                sig=_pm1_int8(sig), post=_pm1_int8(sign * sig[kw.rows ^ 1]))
    cache[leafcells] = plan
    del kw._ndf[leafcells]
    return plan


def nd_marginals_resid(kw, te, leafcells=16):
    plan = _plan(kw, leafcells)
    te = np.asarray(te, float)
    tdir = np.repeat(te, 2)
    sig = plan["sig"]
    vI = np.ascontiguousarray(sig * tdir)                                          # K[a, a^1] = sigma_a t_a
    vS = np.ascontiguousarray(-sig[kw.rows ^ 1] * tdir[kw.rows] * tdir[kw.cols] * kw.ph_real)   # K[d^1, e']
    vals = np.empty(len(kw.rows), np.float64)
    rv = np.zeros(kw.N, np.float64)
    ptr = lambda x: x.ctypes.data_as(_P)
    rc = _lib.nd_skew3r(plan["Nn"], *[ptr(x) for x in plan["head"]], ptr(vI), ptr(vS), *[ptr(x) for x in plan["tail"]],
                        ptr(vals), ptr(rv), _P(_DGEMM), _P(_GETRF), _P(_GETRI))
    if rc == -2:
        raise np.linalg.LinAlgError("Singular matrix")
    if rc != 0:
        raise MemoryError(f"nd_skew3r rc={rc}")
    vals *= tdir[kw.cols] * plan["post"]
    dg = np.bincount(kw.rows, weights=kw.ph_real * vals, minlength=kw.N)   # = np.add.at order: sequential per bin
    assert dg.shape == (kw.N,)                            # as np.add.at into a length-N array (REDACTED_NAME B4.61 m1)
    g = -0.5 * (dg[0::2] + dg[1::2])
    corr = te + (1 - te * te) * g
    a = plan["head"][6].astype(np.int64)                  # aI: one kept entry (a, a^1) per edge, rv[a] = K^{-1}[a, a^1]
    assert 2 * len(a) == kw.N
    kinv = np.empty(kw.N, np.float64)
    kinv[a] = rv[a]
    kinv[a ^ 1] = -rv[a]                                  # K^{-1} is skew
    r = tdir * sig[np.arange(kw.N) ^ 1] * kinv - tdir * dg - 1.0
    return 0.5 * (1 - corr), r


def nd_marginals(kw, te, leafcells=16, want_logdet=False, real=True):
    if not real or want_logdet:
        raise ValueError("nd_kw_cskew3r: real gauge without ln S only")
    P, r = nd_marginals_resid(kw, te, leafcells)
    RMAX.append(float(np.abs(r).max()))
    return P, 0.0, 0j
