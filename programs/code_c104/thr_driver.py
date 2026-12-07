"""REDACTED_NAME DRAFT test driver for speedup #1: TREE's cert_driver.main() unchanged (same arguments, records, resume and
deadline logic), with post3.S3p.committed_pw replaced by r2thr's K-thread version right after cert_driver.activate.
usage: thr_driver.py TREE K q L R Rm mband nsamp seed out [deadline|-] [btype] [full 0|1] [eng code_r2]"""
import os, sys
T, K = os.path.abspath(sys.argv[1]), int(sys.argv[2])
sys.path.insert(0, T)
sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)))
sys.argv = [os.path.join(T, "cert_driver.py")] + sys.argv[3:]
import cert_driver as cd
import r2thr

_act = cd.activate


def activate(eng):
    _act(eng)
    import post3
    r2thr.install(post3, K)


cd.activate = activate
cd.main()
