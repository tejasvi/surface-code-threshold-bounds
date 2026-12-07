"""Hedge certificate driver: post3.py (code_v9, bytes unchanged) with the registered fast path activated
(cfast.activate(trim=True): REDACTED_NAME's fastbuild + nd_kw_c; records bitwise identical to post3.py, test_c_equiv.py).
CLI as post3.py:  python post3c.py q L R Rm mband nsamp seed out [deadline_epoch|-] [btype]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cfast
cfast.activate(trim=True)
import post3

if __name__ == "__main__":
    post3.main()
