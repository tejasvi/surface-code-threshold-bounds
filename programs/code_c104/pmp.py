"""REDACTED_NAME pmp: ctypes wrapper of libpmp.so (pmp.cc), a persistent PyMatching 2.4.0 matcher for one window graph.
PersistentMatching(H, w0): builds the matcher of check matrix H (scipy csc_matrix; explicit zeros are removed in place,
as Matching does) once; .decode(z, w) rewrites the integer weights for w and decodes syndrome z.  The correction must be
bit-identical to pymatching.Matching(H, weights=w).decode(z) (test_pmp.py checks it).
install(module) replaces module.pymatching (post3's) by a shim whose Matching(H, weights=w).decode(z) uses one
persistent matcher per distinct graph structure of H.  Library: PWB_PMP_LIB (default libpmp.so next to this file)."""
import ctypes, hashlib, os
import numpy as np
from scipy.sparse import csc_matrix

_HERE = os.path.dirname(os.path.abspath(__file__))
_lib = ctypes.CDLL(os.environ.get("PWB_PMP_LIB", os.path.join(_HERE, "libpmp.so")))
_P, _I = ctypes.c_void_p, ctypes.c_int64
_lib.pmp_new.restype = _P
_lib.pmp_new.argtypes = [_I, _I, _P, _P, _P, ctypes.c_char_p, _I]
_lib.pmp_decode.restype = _I
_lib.pmp_decode.argtypes = [_P, _P, _P, _I, _P, ctypes.c_char_p, _I]
_lib.pmp_free.restype = None
_lib.pmp_free.argtypes = [_P]


class PersistentMatching:
    def __init__(self, H, w0):
        if not isinstance(H, csc_matrix):
            raise TypeError("pmp: H must be a scipy.sparse.csc_matrix")
        H.eliminate_zeros()
        self.H = H
        self.nrows, self.ncols = H.shape
        self._ip = np.ascontiguousarray(H.indptr, dtype=np.int64)
        self._ix = np.ascontiguousarray(H.indices, dtype=np.int64)
        w0 = np.ascontiguousarray(w0, dtype=np.float64)
        if w0.shape != (self.ncols,):
            raise ValueError("pmp: weights size")
        self._err = ctypes.create_string_buffer(512)
        self._h = _lib.pmp_new(self.nrows, self.ncols, self._ip.ctypes.data, self._ix.ctypes.data, w0.ctypes.data,
                               self._err, 512)
        if not self._h:
            raise ValueError("pmp: " + self._err.value.decode())

    def decode(self, z, w):
        z = np.ascontiguousarray(np.asarray(z, dtype=np.uint8))
        w = np.ascontiguousarray(w, dtype=np.float64)
        if z.ndim != 1 or w.shape != (self.ncols,):
            raise ValueError("pmp: syndrome or weights shape")
        out = np.empty(self.ncols, np.uint8)
        if _lib.pmp_decode(self._h, w.ctypes.data, z.ctypes.data, len(z), out.ctypes.data, self._err, 512) != 0:
            raise ValueError("pmp: " + self._err.value.decode())
        return out

    def __del__(self):
        if getattr(self, "_h", None):
            _lib.pmp_free(self._h)
            self._h = None


class _Bound:
    def __init__(self, shim, H, w):
        self.shim, self.H, self.w = shim, H, w

    def decode(self, z):
        e = self.shim.byid.get(id(self.H))
        if e is None or e[0] is not self.H:
            if not isinstance(self.H, csc_matrix):
                raise TypeError("pmp: H must be a scipy.sparse.csc_matrix")
            self.H.eliminate_zeros()                       # as Matching does, on every H object
            key = (self.H.shape, hashlib.sha256(np.ascontiguousarray(self.H.indptr, dtype=np.int64).tobytes()
                                                + np.ascontiguousarray(self.H.indices, dtype=np.int64).tobytes()).hexdigest())
            pm = self.shim.bykey.get(key)
            if pm is None:
                pm = self.shim.bykey[key] = PersistentMatching(self.H, self.w)
            e = self.shim.byid[id(self.H)] = (self.H, pm)
        return e[1].decode(z, self.w)


class _Shim:
    """Matching(H, weights=w).decode(z) through one persistent matcher per distinct graph structure of H (the 9
    windows of N_1(c) share one); every decode rewrites all weights, so sharing changes no result."""
    def __init__(self):
        self.byid, self.bykey = {}, {}

    def Matching(self, H, weights):
        return _Bound(self, H, weights)


def install(module):
    module.pymatching = _Shim()
