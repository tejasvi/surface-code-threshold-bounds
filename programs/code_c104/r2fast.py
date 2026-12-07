"""code_r2's engine on the code_r1 modules (q = .102 certificate): REDACTED_NAME's fastbuild (vectorised S3p build, the same
arrays as code_r1's build), REDACTED_NAME's cskew3r marginals (nd_kw_cskew3r.py on libndkw_skew3r.so: REDACTED_NAME's skew-symmetric
cskew3 engine plus a recorded residual r_d, which changes no output bit) and REDACTED_NAME's persistent PyMatching 2.4.0 matcher
(pmp.py + libpmp.so, one matcher per window graph structure, corrections bit-identical to Matching(H, w).decode).
activate(trim) patches post3, dual_rect and wdcore in place (idempotent; the first call fixes trim).  trim=True
(certificate): as in cfast.py.  The bytes of post3.py, post3r.py, dual_rect.py, wdcore.py, wdcore_r.py are unchanged.
The decoder's outputs are cskew3's: deterministic, but not bitwise equal to code_r1's (nd_kw_fast / nd_kw_c)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import post3, dual_rect, wdcore
import fastbuild, nd_kw_cskew3r, pmp


def activate(trim=True):
    fastbuild.apply(dual_rect, wdcore, post3, trim=trim)
    assert fastbuild._TRIM[0] == trim, "fast path already activated with the other trim setting"
    post3.nd_marginals = nd_kw_cskew3r.nd_marginals
    if not isinstance(post3.pymatching, pmp._Shim):
        pmp.install(post3)
