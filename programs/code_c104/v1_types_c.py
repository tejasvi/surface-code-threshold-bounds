"""Validation helper (not on the certificate path): cert_h/v1_final_h.py in one process for any block type, also hashing
the committed correction: prints "s sha256(stage-1 outputs of the windows of N_1(c) | committed C) events" per sample.
python v1_types_c.py post3|post3c|post3r|post3rc q L R Rm mband nsamp seed btype"""
import sys, os, hashlib, json
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
drv = sys.argv[1]
if drv in ("post3c", "post3rc"):
    import cfast
    cfast.activate(trim=True)
if drv in ("post3", "post3c"):
    from post3 import S3p
elif drv in ("post3r", "post3rc"):
    from post3r import S3pR as S3p
else:
    sys.exit("driver must be post3, post3c, post3r or post3rc")
q, L, R, Rm, mb, ns, seed = float(sys.argv[2]), *map(int, sys.argv[3:7]), int(sys.argv[7]), int(sys.argv[8])
P = S3p(L, R, Rm, mb, q, sys.argv[9])
rng = np.random.default_rng(seed)
for s in range(ns):
    E = P.sample_errors(rng, q)
    D = P.syndrome(E)
    C, im = P.committed_pw(E, D)
    h = hashlib.sha256()
    for key in P.n1:
        h.update(np.asarray(P.last_outs[key], np.int64).tobytes()); h.update(b"|")
    h.update(np.asarray(C, np.int64).tobytes())
    print(s, h.hexdigest(), json.dumps(P.events(E, C), sort_keys=True), flush=True)
