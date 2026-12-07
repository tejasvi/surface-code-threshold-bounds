"""Validation runner (not on the certificate path): activate the fast path (cfast, trim T or F) and run a V-check script
of the snapshot with its arguments, exactly as if it were run directly.  V6 compares P.last_w, so it runs with trim F.
python vrun_c.py T|F script.py args..."""
import os, sys, runpy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cfast
assert sys.argv[1] in ("T", "F")
cfast.activate(trim=sys.argv[1] == "T")
script = os.path.join(os.path.dirname(os.path.abspath(__file__)), sys.argv[2])
sys.argv = [script] + sys.argv[3:]
runpy.run_path(script, run_name="__main__")
