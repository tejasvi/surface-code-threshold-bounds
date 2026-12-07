"""Validation runner (not on the certificate path): activate code_r2's engine (r2fast, trim T or F) and run a V-check
script of the tree with its arguments, exactly as if it were run directly.  V6 compares P.last_w, so it runs with trim F.
nd_kw_fast.nd_marginals is also set to code_r2's engine, because fullcode_pw_r.py (V4) binds that function for the full
decoder's own stage 1 (with cfast this made no difference, since nd_kw_c is bitwise nd_kw_fast).
python vrun_r2.py T|F script.py args..."""
import os, sys, runpy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r2fast, nd_kw_fast, nd_kw_cskew3r
assert sys.argv[1] in ("T", "F")
r2fast.activate(trim=sys.argv[1] == "T")
nd_kw_fast.nd_marginals = nd_kw_cskew3r.nd_marginals
script = os.path.join(os.path.dirname(os.path.abspath(__file__)), sys.argv[2])
sys.argv = [script] + sys.argv[3:]
try:
    runpy.run_path(script, run_name="__main__")
finally:
    import post3
    R = nd_kw_cskew3r.RMAX
    print(f"vrun_r2: cskew3r calls {len(R)}, max |r_d| {max(R) if R else 0.0:.2e}; persistent matchers"
          f" {len(post3.pymatching.bykey)} for {len(post3.pymatching.byid)} window graphs", flush=True)
