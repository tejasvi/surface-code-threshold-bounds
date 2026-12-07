"""REDACTED_NAME code_r2m memory reductions A and B for code_r2's certificate path (31 Oct 2026).  Both change memory only:
no array value, no arithmetic step and no order of operations is touched, so every output bit is code_r2's.
  B  share_arrays(P): an array that is byte-identical (same dtype, shape, strides and bytes) in several window dicts
     of P.spec and P.windows, or a scipy sparse matrix with the same format, shape, dtype, indptr, indices and data,
     is replaced by one shared object.  Windows of one size have identical H, mmul, midx, cmw, inner_m and band, and
     a window's spec and wdcore dict hold the same fids.  The shared numpy arrays are made read-only, so a later
     in-place write would raise instead of reaching another window.  The shared H stays writable: pmp's shim calls
     H.eliminate_zeros(), as Matching does, which is idempotent.
  A  warm(P): before the first sample, build the cskew3r plan of every distinct RectKW (nd_kw_cskew3r._plan, the call
     the first marginal solve of that window size would make) and the persistent matcher of every distinct window
     graph (one decode of the zero syndrome through post3's pmp shim; every later decode rewrites all weights), with
     gc.collect() + malloc_trim(0) after each step.  The symbolic-prepare and matcher-build transients are then
     returned to the system instead of staying in the heap under the decodes' peak.
     trim(): gc.collect() + malloc_trim(0); drivers call it after every record.
  prepare(P) = share_arrays(P), then warm(P).  Call it after S3pR is built and before the first sample, with code_r2's
  engine already active (r2fast.activate: post3.pymatching must be pmp's shim)."""
import ctypes, gc, hashlib
import numpy as np
import scipy.sparse as sp

try:
    _MT = ctypes.CDLL("libc.so.6").malloc_trim
    _MT.argtypes = [ctypes.c_size_t]
    _MT.restype = ctypes.c_int
except (OSError, AttributeError):                          # not glibc: gc only
    _MT = None


def trim():
    gc.collect()
    if _MT is not None:
        _MT(0)


def _key(v):
    if isinstance(v, np.ndarray):
        if v.dtype == object:
            return None
        return ("nd", v.dtype.str, v.shape, v.strides, hashlib.sha256(np.ascontiguousarray(v).tobytes()).digest())
    if sp.issparse(v) and v.format in ("csc", "csr"):
        h = hashlib.sha256()
        for a in (v.indptr, v.indices, v.data):
            h.update(np.ascontiguousarray(a).tobytes())
        return ("sp", v.format, v.shape, v.dtype.str, v.indptr.dtype.str, v.indices.dtype.str, h.digest())
    return None


def _nbytes(v):
    if isinstance(v, np.ndarray):
        return v.nbytes
    return v.indptr.nbytes + v.indices.nbytes + v.data.nbytes


def share_arrays(P):
    """B: returns (number of replaced entries, bytes of the replaced objects)."""
    pool, uses, nrep, brep = {}, {}, 0, 0
    for d in list(P.spec.values()) + list(P.windows.values()):
        for k, v in list(d.items()):
            key = _key(v)
            if key is None:
                continue
            first = pool.setdefault(key, v)
            uses[key] = uses.get(key, 0) + 1
            if first is not v:
                d[k] = first
                nrep += 1
                brep += _nbytes(v)
    for key, v in pool.items():
        if uses[key] > 1 and isinstance(v, np.ndarray):
            v.flags.writeable = False
    return nrep, brep


def warm(P, leafcells=16):
    """A: returns (distinct window sizes, distinct window graphs)."""
    import post3, nd_kw_cskew3r, pmp
    if not isinstance(post3.pymatching, pmp._Shim):
        raise RuntimeError("r2mem.warm: activate code_r2's engine first (r2fast.activate)")
    trim()
    kws = []
    for s in P.spec.values():
        if not any(s["kw"] is k for k in kws):
            kws.append(s["kw"])
            nd_kw_cskew3r._plan(s["kw"], leafcells)
            trim()
    for s in P.spec.values():
        H = s["H"]
        post3.pymatching.Matching(H, weights=np.ones(H.shape[1])).decode(np.zeros(H.shape[0], np.uint8))
    trim()
    return len(kws), len(post3.pymatching.bykey)


def prepare(P, leafcells=16):
    nrep, brep = share_arrays(P)
    trim()
    nk, nm = warm(P, leafcells)
    return dict(shared_entries=nrep, shared_bytes=brep, window_sizes=nk, matchers=nm)
