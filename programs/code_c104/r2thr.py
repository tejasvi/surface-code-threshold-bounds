"""REDACTED_NAME DRAFT (speedup #1, main GO 02:06Z; not registered): post3's S3' stage 1 (S3p.committed_pw) with the 9 windows of
N_1(c) run in K worker threads.  Each window runs exactly post3.committed_pw's per-window code (canonical reference,
couplings, the cskew3r marginal solve, the weights, the persistent PyMatching decode), so its outputs are the same
bytes; the GIL is released inside the cskew3r kernel and the matcher (ctypes), which is where ~99% of the time goes.
Shared state, handled so that every output bit and every record field stays the single-thread one:
- nd_kw_cskew3r.RMAX: each window computes its max |r_d| exactly as nd_kw_cskew3r.nd_marginals does
  (nd_marginals_resid + float(np.abs(r).max())), and the 9 values are appended in P.spec order after the join;
- the persistent matchers (pmp's shim keeps one per window structure and rewrites its weights in place): Matching(...)
  + decode run under one lock;
- C0 (XOR of each window's own edges), imx (max), last_outs (spec order) are combined after the join in spec order;
  last_w is dropped as fastbuild's trim wrapper does; tmatch is a timing.
install(post3, K) replaces post3.S3p.committed_pw (after cert_driver.activate("code_r2"), MARG ndr16 only)."""
import threading, time
from concurrent.futures import ThreadPoolExecutor
import numpy as np


def install(post3, K):
    import nd_kw_cskew3r as cs
    assert post3.MARG == "ndr16" and post3.nd_marginals is cs.nd_marginals, "activate code_r2 (ndr16) first"
    lock = threading.Lock()
    pool = ThreadPoolExecutor(max_workers=K)

    def one(self, ab, s, D, q, y):
        a, b = ab
        kw = s["kw"]
        Dm = D[s["mx0"]:s["mx0"] + kw.nx, s["my0"]:s["my0"] + kw.ny].astype(bool)
        c0b, c0c = post3.canonical_reference(kw, Dm, s["cmw"])
        c0 = np.concatenate([c0b, c0c])
        te = kw.te(q, c0b, c0c, s["cmp"])
        Pz, r = cs.nd_marginals_resid(kw, te, 16)                     # = cs.nd_marginals(kw, te, 16, False, True)
        rmax, im = float(np.abs(r).max()), 0.0
        Px = np.where(c0, 1 - Pz, Pz)
        w = np.full(len(s["fids"]), self.wq)
        sel = s["band"] & (s["midx"] >= 0)
        p = Px[s["midx"][sel]]
        corner = s["mmul"][sel] == 2
        p = np.where(corner, 0.5 * p + (1 - p) * y * y / (1 + y * y), p)
        p = np.clip(p, 1e-300, 1 - 1e-16)
        w[sel] = np.clip(np.log1p(-p) - np.log(p), -post3.CLIP, post3.CLIP)
        w = w + post3.TIE * self.u[s["fids"]]
        z = D[s["vx"], s["vy"]].astype(np.uint8)
        with lock:
            tm0 = time.time()
            mt = post3.pymatching.Matching(s["H"], weights=w)
            c = mt.decode(z)
            tm = time.time() - tm0
        k = np.nonzero(c)[0]
        fid = s["fids"][k]
        own = (self.eblk_a[fid] == a) & (self.eblk_b[fid] == b)
        return fid, own, im, rmax, tm

    def committed_pw(self, E, D):
        q, y = self.q, self.y
        items = list(self.spec.items())
        res = list(pool.map(lambda it: one(self, it[0], it[1], D, q, y), items))
        C0 = np.zeros(self.m, np.uint8)
        imx, outs = 0.0, {}
        for (ab, _), (fid, own, im, rmax, tm) in zip(items, res):
            imx = max(imx, im)
            C0[fid[own]] ^= 1
            outs[ab] = fid
            cs.RMAX.append(rmax)
            self.tmatch = max(getattr(self, "tmatch", 0.0), tm)
        self.last_outs = outs
        self.last_w = None
        return C0, imx

    post3.S3p.committed_pw = committed_pw
    return pool
