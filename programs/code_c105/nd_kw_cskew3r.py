"""REDACTED_NAME A4 PIN TREE activation shim (REDACTED_LABEL, item E; tree_k10pin, not yet registered): every import of nd_kw_cskew3r gets
REDACTED_NAME's k10 engine nd_kw_skew_selinv (libskew_selinv_k10.so: k8's kernel with part (i'), the recursive-triangle upper
products, behind the switch tri; NOT bit-identical to k8), the same module object, so r2fast.activate, cert_driver's RMAX,
r2thr and the drivers all use it.  The k10 module's import default is tri 0 (k8's arithmetic); this shim sets tri,
tri_min and tri_b to the module's PINS (1, 256, 128) at this first import (r2fast.activate, before any worker thread),
then asserts every parameter equal to PINS and freezes them (REDACTED_NAME B4.123 d2, as the k8f shim); the values are kept as
nd_kw_skew_selinv.FROZEN_PARAMS for the job's engine record.  The library override variable is refused.
Gates passed before this pin: A4_M4TIMING_RULE_v1 (-2.26% paired on M4) and the dd quality control (4.35x rule, 21/21
windows; tri 0 equal to k8f bit for bit in 21/21)."""
import os, sys
assert "PWB_SKEW_SELINV_LIB" not in os.environ, "engine library override"
import nd_kw_skew_selinv
if not getattr(nd_kw_skew_selinv, "FROZEN_PARAMS", None):
    p = nd_kw_skew_selinv.PINS
    nd_kw_skew_selinv.set_params(tri=p["tri"], tri_min=p["tri_min"], tri_b=p["tri_b"])
    nd_kw_skew_selinv.FROZEN_PARAMS = nd_kw_skew_selinv.freeze_params(p)
sys.modules[__name__] = nd_kw_skew_selinv
