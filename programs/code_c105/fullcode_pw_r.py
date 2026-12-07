"""(generic R: post3r.S3pR, types bulk, L0..LK, R0..RK, K = ceil((R+1)/L), rows K+1..ny-K-2) V4 for S3' (template Sec 5): the FULL decoder S3' on planar codes (REDACTED_NAME/src/fullcode.py with the S3' stage 1), and
a per-block comparison with the certification sampler (post3.S3p) on the same errors.

Stage 1 of S3' in the full code, block window W_c (checks within l_inf R of c, clipped to the code):
  marginal window = checks within l_inf Rm of c, clipped to the code; its free boundary consists of every code edge
  leaving it and the rough half-edges (to b1/b2) of its vertices (one merged bundle per perimeter vertex);
  exact marginals (nd_kw), weights clip(log((1-p)/p), +-30) within mband of c, log((1-q)/q) elsewhere, + 1e-3 u_e
  (u from the S3 weight of the edge); PyMatching on the window graph (internal, code-boundary and cut edges); commit
  owned edges.  Levels 0/1/top: fullcode.Code.decode unchanged (original S3 weights).
Comparison: for every block in rows 2..ny-3, (flag, long, nres, reach) from the full decoder's C_0 vs S3p.events on
the patch errors of the block's type (bulk / L0 / L1 / R0 / R1), plus validity of the full correction.
python fullcode_pw.py q L R Rm mband nx ny nsamp seed"""
import sys, os
from math import comb
import numpy as np
import scipy.sparse as sp
import pymatching
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "REDACTED_PATH/src")
import fullcode
from dual_rect import RectKW, canonical_reference
from nd_kw_fast import nd_marginals
from post3 import MARG
from post3r import S3pR as S3p
import math

CLIP, TIE = 30.0, 1e-3


def p_edge_given_parity(m, y):
    """P(a given edge of an m-bundle is present | parity 1) and (| parity 0), edges iid weight y."""
    W = [sum(comb(m, k) * y ** k for k in range(par, m + 1, 2)) for par in (0, 1)]
    Wj = [sum(comb(m - 1, k - 1) * y ** k for k in range(max(par, 1), m + 1, 2)) for par in (0, 1)]
    return Wj[1] / W[1], (Wj[0] / W[0] if W[0] > 0 else 0.0)


class CodePW(fullcode.Code):
    def setup_pw(self, R, Rm, mband, q):
        self.setup(R)
        self.q, self.Rm, self.mband = q, Rm, mband
        self.y = q / (1 - q); self.wq = float(np.log((1 - q) / q))
        self.u = (self.w - 1.0) / 0.02
        self.kwc = {}
        self.wspec = [self._wspec(ib, m) for ib, m in enumerate(self.window_masks_cache)]

    def _wspec(self, ib, vmask):
        L, Rm, H, W = self.L, self.Rm, self.H, self.W
        a, b = divmod(ib, self.ny)
        vs = np.nonzero(vmask)[0]
        vmap = -np.ones(self.n, np.int64); vmap[vs] = np.arange(len(vs))
        ina = vmask[self.eu]
        inb = np.where(self.isint, vmask[np.maximum(self.ev, 0)], False)
        ks = np.nonzero(ina | inb)[0]                     # region_matching order
        rows, cols = [], []
        for j, k in enumerate(ks):
            if self.ev[k] < 0:
                rows.append(vmap[self.eu[k]]); cols.append(j)
            elif ina[k] and inb[k]:
                rows += [vmap[self.eu[k]], vmap[self.ev[k]]]; cols += [j, j]
            else:
                rows.append(vmap[self.eu[k] if ina[k] else self.ev[k]]); cols.append(j)
        Hm = sp.csc_matrix((np.ones(len(rows), np.uint8), (rows, cols)), shape=(len(vs), len(ks)))
        # marginal window
        x0, x1 = max(a * L - Rm, 0), min(a * L + L + Rm, W)
        y0, y1 = max(b * L - Rm, 0), min(b * L + L + Rm, H)
        nx, ny = x1 - x0, y1 - y0
        if (nx, ny) not in self.kwc:
            self.kwc[(nx, ny)] = RectKW(nx, ny)
        kw = self.kwc[(nx, ny)]
        inm = lambda x, y: (x0 <= x < x1) and (y0 <= y < y1)
        cm = np.zeros((nx, ny), np.int64)
        midx = np.full(len(ks), -1, np.int64); mmul = np.zeros(len(ks), np.int64)
        band = np.zeros(len(ks), bool)
        bdist = lambda x, y: max(max(a * L - x, x - (a * L + L - 1), 0), max(b * L - y, y - (b * L + L - 1), 0))
        bund = []
        for j, k in enumerate(ks):
            ux, uy = int(self.vx[self.eu[k]]), int(self.vy[self.eu[k]])
            if self.ev[k] < 0:                               # half-edge at (ux, uy)
                band[j] = bdist(ux, uy) <= self.mband
                if inm(ux, uy):
                    bund.append((j, ux - x0, uy - y0))
                continue
            vx_, vy_ = int(self.vx[self.ev[k]]), int(self.vy[self.ev[k]])
            band[j] = max(bdist(ux, uy), bdist(vx_, vy_)) <= self.mband
            iu, iv = inm(ux, uy), inm(vx_, vy_)
            if iu and iv:
                lx, ly = ux - x0, uy - y0
                midx[j] = kw.hidx[lx, ly] if self.edir[k] == 0 else kw.vidx[lx, ly]
            elif iu or iv:
                px, py = (ux, uy) if iu else (vx_, vy_)
                bund.append((j, px - x0, py - y0))
        for j, lx, ly in bund:
            cm[lx, ly] += 1
            assert kw.pidx[lx, ly] >= 0
            midx[j] = kw.mb + kw.pidx[lx, ly]
        for j, lx, ly in bund:
            mmul[j] = cm[lx, ly]
        cmp_ = cm[kw.pvx, kw.pvy]
        inner = (midx >= 0) & (midx < kw.mb)
        assert inner.sum() == kw.mb
        own = self.eblk[ks] == ib
        return dict(ks=ks, H=Hm, vs=vs, kw=kw, cmp=cmp_, midx=midx, mmul=mmul, band=band, own=own, cmw=cm, mx0=x0, my0=y0)

    def stage1_pw(self, syn, E):
        """S3' stage 1 on the full code: a function of the syndrome alone (E unused; canonical gauge from the window
        syndrome, as in post3)."""
        C0 = np.zeros(self.m, np.uint8)
        y = self.y
        S2 = syn.reshape(self.W, self.H)
        for ib, s in enumerate(self.wspec):
            kw, ks, midx = s["kw"], s["ks"], s["midx"]
            sel = midx >= 0
            Dm = S2[s["mx0"]:s["mx0"] + kw.nx, s["my0"]:s["my0"] + kw.ny].astype(bool)
            c0b, c0c = canonical_reference(kw, Dm, s["cmw"])
            c0 = np.concatenate([c0b, c0c])
            te = kw.te(self.q, c0b, c0c, s["cmp"])
            if MARG == "ndr16":                         # same marginal algorithm as the certification sampler
                Pz, im, _ = nd_marginals(kw, te, 16, want_logdet=False, real=True)
            else:
                Pz, im, _ = nd_marginals(kw, te, want_logdet=False)
            Px = np.where(c0, 1 - Pz, Pz)
            w = np.full(len(ks), self.wq)
            use = s["band"] & sel
            p = Px[midx[use]]
            mm = s["mmul"][use]
            for mval in np.unique(mm):
                if mval >= 2:
                    p1, p0 = p_edge_given_parity(int(mval), y)
                    t = mm == mval
                    p[t] = p[t] * p1 + (1 - p[t]) * p0
            p = np.clip(p, 1e-300, 1 - 1e-16)
            w[use] = np.clip(np.log1p(-p) - np.log(p), -CLIP, CLIP)
            w = w + TIE * self.u[ks]
            mt = pymatching.Matching(s["H"], weights=w)
            c = mt.decode(syn[s["vs"]].astype(np.uint8))
            k = ks[np.nonzero(c)[0]]
            o = self.eblk[k] == ib
            C0[k[o]] = 1
        return C0

    def decode_pw(self, syn, E, a0=4, a1=32):
        """full S3': stage 1 (S3') then fullcode's levels 0/1/top with the original weights."""
        C0 = self.stage1_pw(syn, E)
        Dp = syn ^ self.boundary(C0)
        C1 = np.zeros(self.m, np.uint8)
        unresolved = set(np.unique(self.vblk[Dp == 1]).tolist())
        for lev, a in ((0, a0), (1, a1)):
            nxt = set()
            for K in self.components(unresolved, a):
                reg = self.nbhd(K, a // 2)
                vmask = self.blocks_vertices(reg); kmask = self.blocks_vertices(K)
                par = int(Dp[kmask].sum()) % 2
                touch = bool(np.any(vmask & ((self.vy == 0) | (self.vy == self.H - 1))))
                full = len(reg) == self.nx * self.ny
                if par == 0 or touch or full:
                    C1 ^= self.decode_region(self.region_matching(vmask, False), Dp & kmask)
                else:
                    nxt.update(K)
            unresolved = nxt
        Om = Dp & self.blocks_vertices(unresolved) if unresolved else np.zeros(self.n, np.uint8)
        Ct = self.global_mwpm(Om) if Om.any() else np.zeros(self.m, np.uint8)
        return C0, C0 ^ C1 ^ Ct

    def block_events(self, E, C0, syn, ib):
        """flag/long/nres/reach of block ib from the full-code C0 (wdcore definitions, N_1 clipped to the code)."""
        L, H, W = self.L, self.H, self.W
        a, b = divmod(ib, self.ny)
        Dp = syn ^ self.boundary(C0)
        bm = self.vblk == ib
        nres = int(Dp[bm].sum())
        F = (E ^ C0).astype(bool)
        X0, X1 = max((a - 1) * L, 0), min((a + 2) * L, W)
        Y0, Y1 = (b - 1) * L, (b + 2) * L
        inN = (self.vx >= X0) & (self.vx < X1) & (self.vy >= Y0) & (self.vy < Y1)
        sel = F & self.isint
        uu, vv = self.eu[sel], self.ev[sel]
        keep = inN[uu] & inN[vv]
        uu, vv = uu[keep], vv[keep]
        reach = bm.copy()
        while True:
            new = reach.copy()
            new[vv[reach[uu]]] = True; new[uu[reach[vv]]] = True
            if np.array_equal(new, reach):
                break
            reach = new
        dx = np.maximum(np.maximum(a * L - self.vx, self.vx - (a * L + L - 1)), 0)
        dy = np.maximum(np.maximum(b * L - self.vy, self.vy - (b * L + L - 1)), 0)
        dist = np.maximum(dx, dy)
        maxreach = int(dist[reach].max())
        return dict(flag=bool(nres > 0), long=bool(maxreach >= L), nres=nres, reach=maxreach)


if __name__ == "__main__":
    q, L, R, Rm, mb, nx, ny, n, seed = float(sys.argv[1]), *map(int, sys.argv[2:8]), int(sys.argv[8]), int(sys.argv[9])
    code = CodePW(L, nx, ny)
    code.setup_pw(R, Rm, mb, q)
    eidx = {(int(x), int(y), int(d)): k for k, (x, y, d) in enumerate(zip(code.ex, code.ey, code.edir)) if d < 2}
    K = math.ceil((R + 1) / L)
    btype_of = lambda a: f"L{a}" if a <= K else (f"R{nx - 1 - a}" if a >= nx - 1 - K else "bulk")
    types = {}
    for a in range(nx):
        bt = btype_of(a)
        if bt not in types:
            types[bt] = S3p(L, R, Rm, mb, q, bt)
    rng = np.random.default_rng(seed)
    mism = 0; nblk = 0; nbad = 0; invalid = 0
    for s in range(n):
        E = (rng.random(code.m) < q).astype(np.uint8)
        syn = code.boundary(E)
        C0, C = code.decode_pw(syn, E)
        invalid += not np.array_equal(code.boundary(C), syn)
        for b in range(K + 1, ny - K - 1):                # rough-row convention: K + 1 block rows per side are bad
            for a in range(nx):
                ib = a * ny + b
                ev_full = code.block_events(E, C0, syn, ib)
                bt = btype_of(a)
                P = types[bt]
                sx, sy = (a - P.cx) * L, (b - P.cy) * L
                Ep = np.array([E[eidx[(int(x) + sx, int(y) + sy, int(d))]] if (int(x) + sx, int(y) + sy, int(d)) in eidx else 0
                               for x, y, d in zip(P.ex, P.ey, P.ed)], np.uint8)
                Dp_ = P.syndrome(Ep)
                Cp, _ = P.committed_pw(Ep, Dp_)
                ev_s = P.events(Ep, Cp)
                key = lambda e: (e["flag"], e["long"], e["nres"], e["reach"])
                nblk += 1; nbad += ev_full["flag"] or ev_full["long"]
                if key(ev_full) != key(ev_s):
                    mism += 1
                    print("MISMATCH", s, a, b, bt, ev_full, ev_s)
    print(f"V4 S3' q={q} L={L} R={R} Rm={Rm} mband={mb} code {nx}x{ny} blocks, n={n}: block-event mismatches {mism} "
          f"of {nblk} (bad {nbad}); invalid full corrections {invalid} of {n}")
