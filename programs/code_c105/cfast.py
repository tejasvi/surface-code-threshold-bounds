"""Registered fast path of the hedge certificate on the code_v9 modules (results bitwise identical to code_v9):
REDACTED_NAME's fastbuild (vectorised S3p build: RectKW.__init__, Patch._window in certificate mode, S3p._mwindow/_spec,
WindowSampler.reference) and nd_kw_c (the numeric phase of nd_kw_fast in C, making the same BLAS/LAPACK calls as numpy,
node by node).  activate(trim) patches post3, dual_rect and wdcore in place (idempotent; the first call fixes trim).
trim=True (certificate): RectKW skips Phi/ph (unused by the real-gauge path), S3' specs keep int32 index arrays, and
S3p.last_w is dropped after every committed_pw.  The bytes of post3.py, dual_rect.py, wdcore.py, nd_kw_fast.py are
unchanged."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import post3, dual_rect, wdcore
import fastbuild, nd_kw_c


def activate(trim=True):
    fastbuild.apply(dual_rect, wdcore, post3, trim=trim)
    assert fastbuild._TRIM[0] == trim, "fast path already activated with the other trim setting"
    post3.nd_marginals = nd_kw_c.nd_marginals
