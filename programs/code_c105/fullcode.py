"""REDACTED_NAME decoder S3 on the planar code (code capacity), for validity checks, logical failure rates and an
end-to-end numerical check of the deterministic lemma.

Code: check vertices (x, y), 0 <= x < W, 0 <= y < Hgt (W = nx L, Hgt = ny L); edges h(x,y) = (x,y)-(x+1,y),
v(x,y) = (x,y)-(x,y+1), and code-boundary edges (x,0)-b1, (x,Hgt-1)-b2.  Logical failure: E xor C has odd degree at
b1.  Weights: block-periodic table as in ccwin.py; the boundary edge (x,0)-b1 uses the table entry of v(x,-1) and
(x,Hgt-1)-b2 that of v(x,Hgt-1).

Decoder S3(L, R, a0, a1):
  stage 1: window W_c = l_inf R-neighbourhood of block c (clipped to the code), free BC on cut edges, MWPM;
           commit the edges owned by c (left/lower endpoint in c; boundary edges by their code vertex) -> C_0;
  level 0: components (l_inf <= a0) of flagged blocks; region N_{a0/2}(K); resolve if |D' cap K| even or the region
           touches row 0 or row Hgt-1;
  level 1: components (l_inf <= a1) of the unresolved blocks; region N_{a1/2}(K); same rule (or region = V);
  top    : MWPM of the remaining residual on the whole code.
"""
import numpy as np
import pymatching
import scipy.sparse as sp
from scipy.sparse.csgraph import connected_components

import ccwin

B1, B2 = -1, -2


class Code:
    def __init__(self, L, nx, ny, eta=0.02, wseed=12345):
        self.L, self.nx, self.ny = L, nx, ny
        self.W, self.H = W, H = nx * L, ny * L
        self.n = W * H
        wtab = ccwin.weight_table(L, eta, wseed)
        eu, ev, ew, edir, ex, ey = [], [], [], [], [], []
        for x in range(W):
            for y in range(H):
                if x + 1 < W:
                    eu.append(x * H + y); ev.append((x + 1) * H + y); ew.append(wtab[0, x % L, y % L])
                    edir.append(0); ex.append(x); ey.append(y)
                if y + 1 < H:
                    eu.append(x * H + y); ev.append(x * H + y + 1); ew.append(wtab[1, x % L, y % L])
                    edir.append(1); ex.append(x); ey.append(y)
        for x in range(W):
            eu.append(x * H + 0); ev.append(B1); ew.append(wtab[1, x % L, L - 1]); edir.append(2); ex.append(x); ey.append(0)
            eu.append(x * H + H - 1); ev.append(B2); ew.append(wtab[1, x % L, (H - 1) % L]); edir.append(3)
            ex.append(x); ey.append(H - 1)
        self.eu, self.ev = np.array(eu), np.array(ev)
        self.w = np.array(ew)
        self.edir, self.ex, self.ey = np.array(edir), np.array(ex), np.array(ey)
        self.m = len(eu)
        # owner block of each edge: block of its code endpoint eu (left/lower endpoint)
        self.eblk = (self.ex // L) * ny + (self.ey // L)
        self.vx = np.arange(self.n) // H
        self.vy = np.arange(self.n) % H
        self.vblk = (self.vx // L) * ny + (self.vy // L)
        self.isint = self.ev >= 0
        self._fullpm = None

    # ---------- helpers ----------
    def boundary(self, C):
        """odd-degree code vertices of edge set C (uint8 over edges)."""
        s = np.zeros(self.n, np.int64)
        np.add.at(s, self.eu[C == 1], 1)
        sel = (C == 1) & self.isint
        np.add.at(s, self.ev[sel], 1)
        return (s % 2).astype(np.uint8)

    def logical(self, Z):
        return int(np.sum(Z[self.edir == 2]) % 2)

    def blocks_vertices(self, blks):
        bs = np.zeros(self.nx * self.ny, bool)
        bs[list(blks)] = True
        return bs[self.vblk]

    def region_matching(self, vmask, cut_free):
        """Matching on vertex set vmask: internal edges, code-boundary edges of vmask vertices (to boundary nodes),
        and, if cut_free, every cut edge as an edge to its own boundary node.  Returns (pm, vmap, nnodes)."""
        vs = np.nonzero(vmask)[0]
        vmap = -np.ones(self.n, np.int64)
        vmap[vs] = np.arange(len(vs))
        pm = pymatching.Matching()
        nn = len(vs)
        bnodes = []
        ina = vmask[self.eu]
        inb = np.where(self.isint, vmask[np.maximum(self.ev, 0)], False)
        for k in np.nonzero(ina | inb)[0]:
            if self.ev[k] < 0:                       # code-boundary edge of a region vertex
                pm.add_edge(vmap[self.eu[k]], nn, weight=float(self.w[k]), fault_ids={int(k)})
                bnodes.append(nn); nn += 1
            elif ina[k] and inb[k]:
                pm.add_edge(vmap[self.eu[k]], vmap[self.ev[k]], weight=float(self.w[k]), fault_ids={int(k)})
            elif cut_free:
                ins = self.eu[k] if ina[k] else self.ev[k]
                pm.add_edge(vmap[ins], nn, weight=float(self.w[k]), fault_ids={int(k)})
                bnodes.append(nn); nn += 1
        if bnodes:
            pm.set_boundary_nodes(set(bnodes))
        return pm, vmap, nn

    def decode_region(self, pmv, syn_mask):
        pm, vmap, nn = pmv
        s = np.zeros(nn, np.uint8)
        idx = vmap[np.nonzero(syn_mask)[0]]
        assert np.all(idx >= 0)
        s[idx] = 1
        c = pm.decode(s)
        out = np.zeros(self.m, np.uint8)
        out[: len(c)] = c
        return out

    def global_mwpm(self, syn):
        if self._fullpm is None:
            self._fullpm = self.region_matching(np.ones(self.n, bool), False)
        return self.decode_region(self._fullpm, syn)

    # ---------- decoder ----------
    def window_masks(self, R):
        L, ny = self.L, self.ny
        out = []
        for a in range(self.nx):
            for b in range(ny):
                m = ((self.vx >= a * L - R) & (self.vx < a * L + L + R) & (self.vy >= b * L - R) & (self.vy < b * L + L + R))
                out.append(m)
        return out

    def prepare(self, R):
        self.R = R
        self.win = [self.region_matching(m, True) for m in self.window_masks(R)]

    def components(self, blkset, a):
        nx, ny = self.nx, self.ny
        blks = sorted(blkset)
        lab = {}
        comps = []
        for b0 in blks:
            if b0 in lab:
                continue
            comp = [b0]
            lab[b0] = len(comps)
            st = [b0]
            while st:
                b = st.pop()
                bx, by = divmod(b, ny)
                for c in blks:
                    if c not in lab:
                        cx, cy = divmod(c, ny)
                        if max(abs(cx - bx), abs(cy - by)) <= a:
                            lab[c] = len(comps)
                            comp.append(c)
                            st.append(c)
            comps.append(comp)
        return comps

    def nbhd(self, comp, h):
        ny = self.ny
        out = set()
        for b in comp:
            bx, by = divmod(b, ny)
            for x in range(max(0, bx - h), min(self.nx, bx + h + 1)):
                for y in range(max(0, by - h), min(ny, by + h + 1)):
                    out.add(x * ny + y)
        return out

    def decode(self, syn, a0, a1, info=None):
        L, ny = self.L, self.ny
        C0 = np.zeros(self.m, np.uint8)
        for ib, pmv in enumerate(self.win):
            cw = self.decode_region(pmv, syn & self.window_masks_cache[ib])
            own = self.eblk == ib
            C0[own] = cw[own]
        Dp = syn ^ self.boundary(C0)
        flagged = set(np.unique(self.vblk[Dp == 1]).tolist())
        C1 = np.zeros(self.m, np.uint8)
        unresolved = set(flagged)
        levels = []
        for lev, a in ((0, a0), (1, a1)):
            comps = self.components(unresolved, a)
            nxt = set()
            rec = []
            for K in comps:
                reg = self.nbhd(K, a // 2)
                vmask = self.blocks_vertices(reg)
                kmask = self.blocks_vertices(K)
                par = int(Dp[kmask].sum()) % 2
                touch = bool(np.any(vmask & ((self.vy == 0) | (self.vy == self.H - 1))))
                full = len(reg) == self.nx * self.ny
                if par == 0 or touch or full:
                    CK = self.decode_region(self.region_matching(vmask, False), Dp & kmask)
                    C1 ^= CK
                    rec.append((K, True, CK))
                else:
                    nxt.update(K)
                    rec.append((K, False, None))
            levels.append(rec)
            unresolved = nxt
        Om = Dp & self.blocks_vertices(unresolved) if unresolved else np.zeros(self.n, np.uint8)
        Ct = self.global_mwpm(Om) if Om.any() else np.zeros(self.m, np.uint8)
        C = C0 ^ C1 ^ Ct
        if info is not None:
            info.update(C0=C0, Dp=Dp, flagged=flagged, levels=levels, Om=Om, Ct=Ct, C1=C1)
        return C

    def setup(self, R):
        self.prepare(R)
        self.window_masks_cache = self.window_masks(R)


def selftest(L=8, nx=5, ny=5, R=4, q=0.10, a0=4, a1=8, n=200, seed=1):
    code = Code(L, nx, ny)
    code.setup(R)
    rng = np.random.default_rng(seed)
    nfail_w = nfail_g = 0
    nodd0 = nodd1 = ntop = 0
    for s in range(n):
        E = (rng.random(code.m) < q).astype(np.uint8)
        syn = code.boundary(E)
        info = {}
        C = code.decode(syn, a0, a1, info)
        assert np.array_equal(code.boundary(C), syn), "INVALID correction"
        Cg = code.global_mwpm(syn)
        nfail_w += code.logical(E ^ C)
        nfail_g += code.logical(E ^ Cg)
        nodd0 += sum(1 for K, res, _ in info["levels"][0] if not res)
        nodd1 += sum(1 for K, res, _ in info["levels"][1] if not res)
        ntop += int(info["Om"].any())
    print(f"L={L} {nx}x{ny} R={R} q={q} a0={a0} a1={a1}: valid {n}/{n}; fail REDACTED_NAME {nfail_w} vs MWPM {nfail_g}; "
          f"odd level-0 comps {nodd0}, odd level-1 comps {nodd1}, top-level used {ntop}")


if __name__ == "__main__":
    import sys
    args = [float(x) for x in sys.argv[1:]]
    if args:
        L, nx, ny, R, q, a0, a1, n, seed = args
        selftest(int(L), int(nx), int(ny), int(R), q, int(a0), int(a1), int(n), int(seed))
    else:
        selftest()
