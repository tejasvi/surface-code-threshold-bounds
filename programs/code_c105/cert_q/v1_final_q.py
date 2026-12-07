"""V1 at the registered (q, L, R, Rm, mband) for the q = .102 certificate (REG_q102_D6_v1 Sec. 5: 3 samples per type,
7 types, seed 777), through the certificate driver's own engine path (cert_driver.activate(ENG) and cert_driver.patch),
split across processes: process j of P takes the (type, sample) pairs with index % P == j (pairs in type order, samples
s = 0, 1, 2 drawn in order from default_rng(seed) for each type).  Per pair it prints
   "<type> <s> sha256(stage-1 edge sets of the 9 windows of N_1(c) | committed C0) <events>"
Concatenate and sort: the file is the same for any P.
usage: v1_final_q.py q L R Rm mband nsamp_per_type seed j P [ENG=nd_kw_c]   (env S3P_NO_MWPM=1, as the driver)"""
import sys, os, hashlib, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import numpy as np
import cert_driver as cd
q, L, R, Rm, mb, ns, seed, j, NP = float(sys.argv[1]), *map(int, sys.argv[2:6]), int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]), int(sys.argv[9])
cd.activate(sys.argv[10] if len(sys.argv) > 10 else "nd_kw_c")
types = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
idx = 0
for t in types:
    mine = [s for s in range(ns) if (idx + s) % NP == j]
    if mine:
        P = cd.patch(q, L, R, Rm, mb, t)
        rng = np.random.default_rng(seed)
        for s in range(ns):
            E = P.sample_errors(rng, q)
            if s not in mine:
                continue
            D = P.syndrome(E)
            C, im = P.committed_pw(E, D)
            h = hashlib.sha256()
            for key in P.n1:
                h.update(np.asarray(P.last_outs[key], np.int64).tobytes()); h.update(b"|")
            h.update(np.ascontiguousarray(C, dtype=np.uint8).tobytes())
            print(t, s, h.hexdigest(), json.dumps(P.events(E, C), sort_keys=True), flush=True)
    idx += ns
