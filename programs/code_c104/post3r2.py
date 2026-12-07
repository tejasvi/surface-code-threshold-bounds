"""code_r2 certificate driver for R >= L (q = .102): code_r1's S3pR (post3r.py, bytes unchanged) with code_r2's engine
(r2fast.activate(trim=True)), writing rec_main's records: post3r.py's fields plus eng, c0sha, wsha and rmax_w (the max
|r_d| of every window, a diagnostic only, never a gate).
REDACTED_NAME code_r2m: also memory reductions A and B (r2mem.prepare after the build, r2mem.trim after every record) and C
(nd_kw_cskew3r's int8 sign arrays); records bit-identical to code_r2's.
CLI as post3r.py:  python post3r2.py q L R Rm mband nsamp seed out [deadline_epoch|-] [btype]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r2fast
r2fast.activate(trim=True)
import nd_kw_cskew3r, rec_main, r2mem

if __name__ == "__main__":
    rec_main.main("code_r2", nd_kw_cskew3r.RMAX, prepare=r2mem.prepare, after_record=r2mem.trim)
