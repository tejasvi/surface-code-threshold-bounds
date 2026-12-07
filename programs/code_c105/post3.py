"""Route 2 pilot P1/P2 (PREREG_PW_S3_TEMPLATE_v1 REDACTED_SHA, Sec 2 and 7): plain MWPM-S3 vs posterior-weighted S3'
on the SAME error samples (paired), bulk type, wdcore geometry and events.

S3' stage 1 for block c (template Sec 2):
  1. marginal window = checks within l_inf distance Rm <= R of c (free boundary: every cut edge to f, two at window
     corners); exact posterior marginals P_e at the matched uniform weight, all edges at once (dual Kac-Ward,
     nested-dissection selected inversion nd_kw.nd_marginals (default; = RGF to 2e-12) or block-tridiagonal
     recursive Green's functions dual_rect.rgf_marginals (S3P_MARG=rgf), complex128, fixed order);
  2. weights on S3's canonical window graph of radius R:
       w'_e = clip(log((1-P_e)/P_e), -30, 30)   for edges within l_inf distance mband of c (distance of an edge =
                                                max over its endpoints) that are edges of the marginal window,
       w'_e = log((1-q)/q)                      otherwise,
     plus the tie perturbation 1e-3 u_e (S3's u-table, wseed 12345: u = (wtab - 1)/0.02);
     a cut edge of the marginal window uses its bundle marginal (single: P(odd); window corner pair:
     P(odd)/2 + P(even) y^2/(1+y^2));
  3./4. minimum-weight correction (PyMatching 2.4.0, negative weights = the standard flip) on the canonical window
     graph (window vertices in lexicographic order, edges in canonical order, cut edges to the boundary);
  5. commit the edges owned by c.
Plain S3: wdcore's window matchers (weights 1 + 0.02 u).  Events: flag / long (wdcore definitions).
python post3.py q L R Rm mband nsamp seed out [deadline_epoch|-] [btype bulk|L0|L1|R0|R1]"""
import sys, os, json, time
import numpy as np
import scipy.sparse as sp
import pymatching
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, "REDACTED_PATH/src")
from wdcore import Patch
from post_s3 import PostPatch
from dual_rect import RectKW, rgf_marginals, window_cutmult, canonical_reference
from nd_kw_fast import nd_marginals      # REDACTED_NAME's engine REDACTED_SHA: bitwise identical to nd_kw 04c8b208 (n up to 719)
# marginal algorithm: "ndr16" (registered for the certificate: real gauge, leaves <= 16 cells), "nd" (pilot: complex,
# leaves <= 32 cells; same marginals to ~1e-11), "rgf" (block-tridiagonal Green's functions)
MARG = os.environ.get("S3P_MARG", "ndr16")
NO_MWPM = os.environ.get("S3P_NO_MWPM", "0") == "1"      # certificate runs: skip the plain-S3 comparison decode

CLIP = 30.0
TIE = 1e-3


class S3p(Patch):
    def __init__(self, L, R, Rm, mband, q, btype="bulk"):
        super().__init__(L, R, btype)
        assert Rm <= R < L
        self.q, self.Rm, self.mband = q, Rm, mband
        self.y = q / (1 - q)
        self.wq = float(np.log((1 - q) / q))
        self.u = (self.w - 1.0) / 0.02                 # S3's u-table per patch edge
        self.kwcache = {}
        self.spec = {}
        for (a, b) in self.n1:
            self.spec[(a, b)] = self._spec(a, b)

    def _mwindow(self, a, b):
        """marginal window of block (a, b): checks within l_inf distance Rm, clipped to the code; cut bundles count
        the code edges leaving the window (none across a smooth code boundary)."""
        L, Rm = self.L, self.Rm
        x0, x1 = a * L - Rm, a * L + L + Rm
        if self.xmin is not None:
            x0 = max(x0, self.xmin)
        if self.xmax is not None:
            x1 = min(x1, self.xmax)
        y0, y1 = b * L - Rm, b * L + L + Rm
        nx, ny = x1 - x0, y1 - y0
        if (nx, ny) not in self.kwcache:
            self.kwcache[(nx, ny)] = RectKW(nx, ny)
        kw = self.kwcache[(nx, ny)]
        cm = np.zeros((nx, ny), np.int64)
        for i in range(kw.P):
            px, py = int(kw.pvx[i]), int(kw.pvy[i])
            gx, gy = px + x0, py + y0
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                hx, hy = gx + dx, gy + dy
                outside = not (x0 <= hx < x1 and y0 <= hy < y1)
                incode = (self.xmin is None or hx >= self.xmin) and (self.xmax is None or hx < self.xmax)
                if outside and incode:
                    cm[px, py] += 1
        return kw, cm, x0, y0

    def _spec(self, a, b):
        L, R, Rm = self.L, self.R, self.Rm
        kw, cmw, ox, oy = self._mwindow(a, b)
        nmx, nmy = kw.nx, kw.ny
        win = self.windows[(a, b)]
        fids = win["fids"]                              # canonical window edges -> patch edge ids
        nv = win["nv"]
        node = {(int(x), int(y)): i for i, (x, y) in enumerate(zip(win["vx"], win["vy"]))}   # patch-relative coords
        rows, cols = [], []
        for j, k in enumerate(fids):
            x, y, d = int(self.ex[k]) - self.x_lo, int(self.ey[k]) - self.y_lo, int(self.ed[k])
            u = (x, y); v = (x + 1, y) if d == 0 else (x, y + 1)
            for w_ in (u, v):
                if w_ in node:
                    rows.append(node[w_]); cols.append(j)
        H = sp.csc_matrix((np.ones(len(rows), np.uint8), (rows, cols)), shape=(nv, len(fids)))
        # marginal-window index of each canonical window edge (-1 if not an edge of the marginal window)
        midx = np.full(len(fids), -1, np.int64); mmul = np.zeros(len(fids), np.int64)
        band = np.zeros(len(fids), bool)
        bx0, bx1, by0, by1 = a * L, a * L + L - 1, b * L, b * L + L - 1
        dist = lambda px, py: max(max(bx0 - px, px - bx1, 0), max(by0 - py, py - by1, 0))
        for j, k in enumerate(fids):
            x, y, d = int(self.ex[k]), int(self.ey[k]), int(self.ed[k])
            xx, yy = (x + 1, y) if d == 0 else (x, y + 1)
            band[j] = max(dist(x, y), dist(xx, yy)) <= self.mband
            lu_, lv = (x - ox, y - oy), (xx - ox, yy - oy)
            iu = 0 <= lu_[0] < nmx and 0 <= lu_[1] < nmy; iv = 0 <= lv[0] < nmx and 0 <= lv[1] < nmy
            if iu and iv:
                midx[j] = kw.hidx[lu_] if d == 0 else kw.vidx[lu_]
            elif iu or iv:
                w_ = lu_ if iu else lv
                midx[j] = kw.mb + kw.pidx[w_]
                mmul[j] = cmw[w_]
        # reference map: marginal-window edge -> patch edges (inner: one; bundle: its cut edges)
        inner_m = midx[(midx >= 0) & (midx < kw.mb)]
        inner_p = fids[(midx >= 0) & (midx < kw.mb)]
        cut_m = midx[midx >= kw.mb]; cut_p = fids[midx >= kw.mb]
        assert len(np.unique(inner_m)) == len(inner_m) == kw.mb, "marginal window must lie inside the R-window graph"
        cmp_ = cmw[kw.pvx, kw.pvy]
        # every actual cut edge of the marginal window appears once among the canonical window edges
        assert len(cut_m) == int(cmp_.sum())
        return dict(H=H, fids=fids, midx=midx, mmul=mmul, band=band, inner_m=inner_m, inner_p=inner_p,
                    cut_m=cut_m, cut_p=cut_p, nv=nv, vx=win["vx"], vy=win["vy"], kw=kw, cmp=cmp_,
                    cmw=cmw, mx0=ox - self.x_lo, my0=oy - self.y_lo)

    def committed_pw(self, E, D):
        """S3' stage 1 on the 9 windows of N_1(c): a function of the patch syndrome D ALONE (E is not used; the gauge
        reference c0 of each marginal window is the canonical chain of its window syndrome, REDACTED_NAME 12g)."""
        q, y = self.q, self.y
        C0 = np.zeros(self.m, np.uint8)
        imx = 0.0
        outs = {}; self.last_w = {}
        for (a, b), s in self.spec.items():
            kw = s["kw"]
            Dm = D[s["mx0"]:s["mx0"] + kw.nx, s["my0"]:s["my0"] + kw.ny].astype(bool)
            c0b, c0c = canonical_reference(kw, Dm, s["cmw"])
            c0 = np.concatenate([c0b, c0c])
            te = kw.te(q, c0b, c0c, s["cmp"])
            if MARG == "ndr16":
                Pz, im, _ = nd_marginals(kw, te, 16, want_logdet=False, real=True)
            elif MARG == "nd":
                Pz, im, _ = nd_marginals(kw, te, want_logdet=False)
            else:
                Pz, im = rgf_marginals(kw, te)
            imx = max(imx, im)
            Px = np.where(c0, 1 - Pz, Pz)
            w = np.full(len(s["fids"]), self.wq)
            sel = s["band"] & (s["midx"] >= 0)
            p = Px[s["midx"][sel]]
            corner = s["mmul"][sel] == 2
            p = np.where(corner, 0.5 * p + (1 - p) * y * y / (1 + y * y), p)
            p = np.clip(p, 1e-300, 1 - 1e-16)
            w[sel] = np.clip(np.log1p(-p) - np.log(p), -CLIP, CLIP)
            w = w + TIE * self.u[s["fids"]]
            self.last_w[(a, b)] = w
            tm0 = time.time()
            mt = pymatching.Matching(s["H"], weights=w)
            c = mt.decode(D[s["vx"], s["vy"]].astype(np.uint8))
            self.tmatch = max(getattr(self, "tmatch", 0.0), time.time() - tm0)
            k = np.nonzero(c)[0]; fid = s["fids"][k]
            own = (self.eblk_a[fid] == a) & (self.eblk_b[fid] == b)
            C0[fid[own]] ^= 1
            outs[(a, b)] = fid
        self.last_outs = outs
        return C0, imx

    events = PostPatch.events


def main():
    q, L, R, Rm, mband = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ns, seed, out = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    deadline = float(sys.argv[9]) if len(sys.argv) > 9 and sys.argv[9] != "-" else None
    btype = sys.argv[10] if len(sys.argv) > 10 else "bulk"
    t0 = time.time()
    P = S3p(L, R, Rm, mband, q, btype)
    if NO_MWPM:                                  # the plain-S3 Matching objects are not needed: free them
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
            Cm = None if NO_MWPM else PostPatch.committed(P, E, "mwpm")[0]
            t2 = time.time()
            D = P.syndrome(E)
            P.tmatch = 0.0
            Cp, im = P.committed_pw(E, D)
            t3 = time.time()
            rec = dict(q=q, L=L, R=R, Rm=Rm, mband=mband, seed=seed, s=s, marg=MARG, btype=btype,
                       mwpm=None if Cm is None else P.events(E, Cm), pw=P.events(E, Cp),
                       same=None if Cm is None else bool(np.array_equal(Cm, Cp)), im_pw=im, tmatch=round(P.tmatch, 4),
                       t_mwpm=round(t2 - t1, 3), t_pw=round(t3 - t2, 3))
            f.write(json.dumps(rec) + "\n"); f.flush()
    print(f"post3 q={q} L={L} R={R} Rm={Rm} mband={mband}: build {tb:.1f}s", flush=True)


if __name__ == "__main__":
    main()
