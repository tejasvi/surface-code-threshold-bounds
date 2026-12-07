"""Generic-R S3' (window radius R may exceed L; REDACTED_NAME 8.4 stage 1, any R): the registered S3' stage 1 of post3.S3p
(code_v9: canonical reference chain from the window syndrome, exact marginals by nd_kw_fast, clipped log-odds + 1e-3 u,
PyMatching on the canonical window graph, owned edges) on the generic-R patch wdcore_r.PatchR (types bulk, L0..LK,
R0..RK, K = ceil((R+1)/L)).  post3.py and wdcore.py are imported unchanged; only the patch geometry is generalised.
For R < L the patch, error stream, window graphs and outputs coincide with post3.S3p bitwise (check: test_r_regress.py).
CLI as post3.py:  python post3r.py q L R Rm mband nsamp seed out [deadline_epoch|-] [btype]"""
import os, sys, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import post3
from post3 import S3p, PostPatch
from wdcore_r import PatchR


class S3pR(S3p):
    def __init__(self, L, R, Rm, mband, q, btype="bulk"):
        PatchR.__init__(self, L, R, btype)
        assert Rm <= R
        self.q, self.Rm, self.mband = q, Rm, mband
        self.y = q / (1 - q)
        self.wq = float(np.log((1 - q) / q))
        self.u = (self.w - 1.0) / 0.02                 # S3's u-table per patch edge
        self.kwcache = {}
        self.spec = {}
        for (a, b) in self.n1:
            self.spec[(a, b)] = self._spec(a, b)


def main():
    q, L, R, Rm, mband = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ns, seed, out = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    deadline = float(sys.argv[9]) if len(sys.argv) > 9 and sys.argv[9] != "-" else None
    btype = sys.argv[10] if len(sys.argv) > 10 else "bulk"
    t0 = time.time()
    P = S3pR(L, R, Rm, mband, q, btype)
    if post3.NO_MWPM:
        for w in P.windows.values():
            w["pm"] = None
        P._pm_cache.clear()
    tb = time.time() - t0
    rng = np.random.default_rng(seed)
    done = sum(1 for _ in open(out)) if os.path.exists(out) else 0
    with open(out, "a") as f:
        for s in range(ns):
            E = P.sample_errors(rng, q)
            if s < done:
                continue
            if deadline and time.time() > deadline:
                break
            t1 = time.time()
            Cm = None if post3.NO_MWPM else PostPatch.committed(P, E, "mwpm")[0]
            t2 = time.time()
            D = P.syndrome(E)
            P.tmatch = 0.0
            Cp, im = P.committed_pw(E, D)
            t3 = time.time()
            rec = dict(q=q, L=L, R=R, Rm=Rm, mband=mband, seed=seed, s=s, marg=post3.MARG, btype=btype,
                       mwpm=None if Cm is None else P.events(E, Cm), pw=P.events(E, Cp),
                       same=None if Cm is None else bool(np.array_equal(Cm, Cp)), im_pw=im, tmatch=round(P.tmatch, 4),
                       t_mwpm=round(t2 - t1, 3), t_pw=round(t3 - t2, 3))
            f.write(json.dumps(rec) + "\n"); f.flush()
    print(f"post3r q={q} L={L} R={R} Rm={Rm} mband={mband} {btype}: build {tb:.1f}s", flush=True)


if __name__ == "__main__":
    main()
