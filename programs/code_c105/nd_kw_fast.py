"""REDACTED_NAME nd_kw_fast, tier T1: the nested-dissection Kac-Ward engine of REDACTED_NAME/nd_kw.py with the SAME floating-point
operations in the same order (marginals bitwise identical to nd_kw b36cbfb6 / e758ffa7 on the same platform), and
less setup time and memory traffic:
  1. setup (_prepare) in O(N) instead of O(leaves x N): the leaf of every cell by painting leaf rectangles on a grid,
     the successor pairs of every leaf by one stable argsort (the same index arrays, in the same order);
  2. fronts are assembled in one reused workspace (zeroed, as np.zeros did), original entries scattered by flat
     indices, and children's Schur complements added block by block over the contiguous runs of upos_in_parent
     (np.add with out=: the same single addition per entry, no gather/scatter temporaries);
  3. S = MUU - MUF @ X is formed in the product's buffer (np.subtract out=);
  4. backward: ZUU is copied run by run straight into the node's Z, and ZFU, ZUF, ZFF are written by matmul/subtract
     out= straight into Z's blocks (no assembly copies); leaves use a reused workspace for Z.
Every matmul operand and output is a C-ordered block with unit column stride (BLAS-able), as in nd_kw, so numpy
issues the same zgemm/dgemm calls.  The symbolic analysis (_symbolic, _leaf_regions) is nd_kw's code, copied verbatim.
API as nd_kw 04c8b208: nd_marginals(kw, te, leafcells=32, want_logdet=True, real=False) -> (P(z_e = 1), max |Im g|,
ln S); real=True is REDACTED_NAME's real gauge (kw.ph_real, float64), bitwise identical to nd_kw's real path."""
import numpy as np


class _Node:
    __slots__ = ("F", "U", "idx", "children", "parent", "a_r", "a_c", "a_e", "cpos", "upos_in_parent",
                 "invFF", "MFU", "MUF", "S", "Z", "nf",
                 "fl_diag", "fl_od", "e_od", "runs", "pend", "leaf")


# ---- symbolic analysis: nd_kw._symbolic and nd_kw._leaf_regions, verbatim -----------------------------------------
def _symbolic(kw, leafcells):
    nx, ny = kw.nx, kw.ny
    m2 = kw.N
    # dual endpoints of each directed edge, cells
    cell = np.rint(kw.coords - 0.5).astype(np.int64)
    dual = kw._dual
    tail = np.empty(m2, np.int64); head = np.empty(m2, np.int64)
    tail[0::2] = dual[:, 0]; head[0::2] = dual[:, 1]; tail[1::2] = dual[:, 1]; head[1::2] = dual[:, 0]
    tx, ty = cell[tail, 0], cell[tail, 1]
    hx, hy = cell[head, 0], cell[head, 1]
    nodes = []

    def inside(xs, ys, reg):
        x0, x1, y0, y1 = reg
        return (xs >= x0) & (xs <= x1) & (ys >= y0) & (ys <= y1)

    def build(reg, interior, U, parent):
        x0, x1, y0, y1 = reg
        nd = _Node(); nd.children = []; nd.parent = parent
        ncell = (x1 - x0 + 1) * (y1 - y0 + 1)
        if ncell <= leafcells or (x1 == x0 and y1 == y0):
            nd.F = interior; nd.U = U
            nodes.append(nd)
            return nd
        if (x1 - x0) >= (y1 - y0):
            s = (x0 + x1) // 2
            r1, r2 = (x0, s, y0, y1), (s + 1, x1, y0, y1)
        else:
            s = (y0 + y1) // 2
            r1, r2 = (x0, x1, y0, s), (x0, x1, s + 1, y1)
        it1 = inside(tx[interior], ty[interior], r1); ih1 = inside(hx[interior], hy[interior], r1)
        it2 = inside(tx[interior], ty[interior], r2); ih2 = inside(hx[interior], hy[interior], r2)
        F = interior[(it1 & ih2) | (it2 & ih1)]
        in1 = interior[it1 & ih1]; in2 = interior[it2 & ih2]
        cand = np.concatenate([U, F])
        c1 = inside(tx[cand], ty[cand], r1) ^ inside(hx[cand], hy[cand], r1)
        c2 = inside(tx[cand], ty[cand], r2) ^ inside(hx[cand], hy[cand], r2)
        ch1 = build(r1, in1, cand[c1], nd)
        ch2 = build(r2, in2, cand[c2], nd)
        nd.children = [ch1, ch2]
        nd.F = F; nd.U = U
        nodes.append(nd)                      # post-order
        return nd

    allv = np.arange(m2)
    reg0 = (int(cell[:, 0].min()), int(cell[:, 0].max()), int(cell[:, 1].min()), int(cell[:, 1].max()))
    root = build(reg0, allv, np.zeros(0, np.int64), None)
    # elimination node of each variable
    node_of = np.full(m2, -1, np.int64)
    for k, nd in enumerate(nodes):
        assert np.all(node_of[nd.F] == -1)
        node_of[nd.F] = k
        nd.nf = len(nd.F)
        nd.idx = np.concatenate([nd.F, nd.U]).astype(np.int64)
    assert np.all(node_of >= 0)
    # original entries: diagonal (d, d) and successor pairs (rows[k], cols[k]); assign to the earlier node
    er = np.concatenate([np.arange(m2), kw.rows]); ec = np.concatenate([np.arange(m2), kw.cols])
    eid = np.concatenate([-1 - np.arange(m2), np.arange(len(kw.rows))])     # <0: diagonal
    owner = np.minimum(node_of[er], node_of[ec])
    order = np.argsort(owner, kind="stable")
    bnd = np.searchsorted(owner[order], np.arange(len(nodes) + 1))
    pos = np.full(m2, -1, np.int64)
    for k, nd in enumerate(nodes):
        pos[nd.idx] = np.arange(len(nd.idx))
        sel = order[bnd[k]:bnd[k + 1]]
        r, c = pos[er[sel]], pos[ec[sel]]
        assert np.all(r >= 0) and np.all(c >= 0), "entry outside its front"
        nd.a_r, nd.a_c, nd.a_e = r, c, eid[sel]
        for ch in nd.children:
            ch.upos_in_parent = pos[ch.U]
            assert np.all(ch.upos_in_parent >= 0)
        pos[nd.idx] = -1
    return dict(nodes=nodes, root=root, tail=tail, head=head, cell=cell, node_of=node_of, reg0=reg0,
                leafcells=leafcells)


def _leaf_regions(kw, sym):
    """region (x0, x1, y0, y1) of every leaf, by replaying the split rule."""
    regs = []
    leafcells = sym["leafcells"]

    def rec(reg):
        x0, x1, y0, y1 = reg
        ncell = (x1 - x0 + 1) * (y1 - y0 + 1)
        if ncell <= leafcells or (x1 == x0 and y1 == y0):
            regs.append(reg); return
        if (x1 - x0) >= (y1 - y0):
            s = (x0 + x1) // 2; rec((x0, s, y0, y1)); rec((s + 1, x1, y0, y1))
        else:
            s = (y0 + y1) // 2; rec((x0, x1, y0, s)); rec((x0, x1, s + 1, y1))
    rec(sym["reg0"])
    return regs


# ---- fast setup ------------------------------------------------------------------------------------------------
RUNS_MAX = 6          # extend-add / ZUU copy by blocks if upos_in_parent has at most this many contiguous runs
RUNS_MIN_U = 160      # extend-add of a child with a smaller U: one np.ix_ call (index cached) instead of blocks


def _runs(p):
    """contiguous runs of p: list of (src_start, dst_start, length) with p[src:src+l] = dst, dst+1, ..."""
    if len(p) == 0:
        return []
    br = np.nonzero(np.diff(p) != 1)[0] + 1
    st = np.concatenate([[0], br]); en = np.concatenate([br, [len(p)]])
    return [(int(a), int(p[a]), int(b - a)) for a, b in zip(st, en)]


def _prepare(kw, leafcells=32):
    cache = getattr(kw, "_ndf", None)
    if cache is None:
        cache = kw._ndf = {}
    if leafcells in cache:
        return cache[leafcells]
    if not hasattr(kw, "_dual"):
        raise RuntimeError("RectKW lacks _dual")
    sym = _symbolic(kw, leafcells)
    nodes = sym["nodes"]
    leaves = [nd for nd in nodes if not nd.children]
    regs = _leaf_regions(kw, sym)
    assert len(regs) == len(leaves)
    # leaf index of each cell: paint the leaf rectangles (they tile the bounding box reg0) on a grid
    cell = sym["cell"]
    gx0, gx1, gy0, gy1 = sym["reg0"]
    grid = np.full((gx1 - gx0 + 1, gy1 - gy0 + 1), -1, np.int64)
    for li, (x0, x1, y0, y1) in enumerate(regs):
        grid[x0 - gx0:x1 - gx0 + 1, y0 - gy0:y1 - gy0 + 1] = li
    lid = grid[cell[:, 0] - gx0, cell[:, 1] - gy0]
    assert np.all(lid >= 0)
    # successor pairs: d = rows, e' = cols, shared cell = head(d); grouped by leaf, ascending inside each leaf
    d = kw.rows; e2 = kw.cols
    shared = sym["head"][d]
    pl = lid[shared]
    order = np.argsort(pl, kind="stable")
    bnd = np.searchsorted(pl[order], np.arange(len(leaves) + 1))
    gpos_e, gpos_d = np.empty(len(d), np.int64), np.empty(len(d), np.int64)
    pos = np.full(kw.N, -1, np.int64)
    pair_sel = []
    for li, nd in enumerate(leaves):
        sel = order[bnd[li]:bnd[li + 1]]
        pos[nd.idx] = np.arange(len(nd.idx))
        gpos_e[sel] = pos[e2[sel]]; gpos_d[sel] = pos[d[sel]]
        assert np.all(gpos_e[sel] >= 0) and np.all(gpos_d[sel] >= 0)
        pos[nd.idx] = -1
        pair_sel.append(sel)
        nd.leaf = li
    sym["leaves"] = leaves
    sym["pair_leaf"] = pl; sym["pair_e"] = gpos_e; sym["pair_d"] = gpos_d
    sym["pair_sel"] = pair_sel
    # numeric-phase helpers: flat scatter indices of the original entries, runs of children in parent fronts
    maxn = 1; maxleaf = 1
    for nd in nodes:
        n = len(nd.idx)
        diag = nd.a_e < 0
        nd.fl_diag = nd.a_r[diag] * n + nd.a_c[diag]
        od = ~diag
        nd.fl_od = nd.a_r[od] * n + nd.a_c[od]
        nd.e_od = nd.a_e[od]
        maxn = max(maxn, n)
        if not nd.children:
            maxleaf = max(maxleaf, n)
        if nd.parent is not None:
            r = _runs(nd.upos_in_parent)
            nd.runs = r if len(r) <= RUNS_MAX else None              # ZUU copy (and big extend-adds) by blocks
            small = nd.runs is None or len(nd.upos_in_parent) < RUNS_MIN_U
            nd.cpos = np.ix_(nd.upos_in_parent, nd.upos_in_parent) if small else None
    sym["maxn"] = maxn; sym["maxleaf"] = maxleaf
    sym["ws"] = {}
    cache[leafcells] = sym
    return sym


# ---- numeric phase ---------------------------------------------------------------------------------------------
def nd_marginals(kw, te, leafcells=32, want_logdet=True, real=False):
    """P(z_e = 1) for every edge of the RectKW model with couplings te; also returns max |Im g| and ln S (ln S only if
    want_logdet; the marginals are bitwise identical either way).  real=True: REDACTED_NAME's real gauge (kw.ph_real = +-1,
    float64), with nd_kw's operations for that path."""
    sym = _prepare(kw, leafcells)
    nodes = sym["nodes"]
    dt = np.float64 if real else np.complex128
    if dt not in sym["ws"]:
        sym["ws"][dt] = (np.empty(sym["maxn"] * sym["maxn"], dt), np.empty(sym["maxleaf"] * sym["maxleaf"], dt))
    ws, wz = sym["ws"][dt]
    tdir = np.repeat(np.asarray(te, float), 2)
    phs = kw.ph_real if real else kw.ph
    offv = -tdir[kw.rows] * phs                    # A[d, e'] = -t_d ph(d, e')
    logdet = 0.0 + 0.0j
    add, sub, mm, neg = np.add, np.subtract, np.matmul, np.negative
    # forward: multifrontal LU with dense fronts
    for nd in nodes:
        n = len(nd.idx); f = nd.nf
        Mf = ws[:n * n]
        Mf.fill(0)
        M = Mf.reshape(n, n)
        Mf[nd.fl_diag] += 1.0
        Mf[nd.fl_od] += offv[nd.e_od]
        for ch in nd.children:
            S = ch.S
            if ch.cpos is not None:
                M[ch.cpos] += S
            else:
                for (s0, d0, l0) in ch.runs:
                    for (s1, d1, l1) in ch.runs:
                        blk = M[d0:d0 + l0, d1:d1 + l1]
                        add(blk, S[s0:s0 + l0, s1:s1 + l1], out=blk)
            ch.S = None
        if f:
            MFF = M[:f, :f]
            if want_logdet:
                sign, ld = np.linalg.slogdet(MFF)
                logdet += ld + np.log(complex(sign))
            inv = np.linalg.inv(MFF)
            nd.invFF = inv
            nd.MUF = M[f:, :f].copy()
            X = inv @ M[:f, f:]                       # X = invFF @ MFU
            nd.MFU = X
            T = nd.MUF @ X
            sub(M[f:, f:], T, out=T)                  # S = MUU - MUF @ X
            nd.S = T
        else:
            nd.invFF = np.zeros((0, 0), dt)
            nd.MFU = np.zeros((0, n), dt); nd.MUF = np.zeros((n, 0), dt)
            nd.S = M.copy()
    # backward: selected inversion (root first); ZUU copied from the parent's Z into the node's Z, the parent's Z freed
    # once both children have read it; leaves gather their marginal entries from a reused workspace
    vals = np.empty(len(kw.rows), dt)
    pair_sel, pair_e, pair_d = sym["pair_sel"], sym["pair_e"], sym["pair_d"]
    for nd in reversed(nodes):
        f = nd.nf; n = len(nd.idx)
        if nd.children:
            Z = np.empty((n, n), dt)
        else:
            Z = wz[:n * n].reshape(n, n)
        ZUU = Z[f:, f:]
        par = nd.parent
        if par is not None:
            PZ = par.Z
            if nd.runs is None:
                ZUU[...] = PZ[nd.cpos]
            else:
                for (s0, d0, l0) in nd.runs:
                    for (s1, d1, l1) in nd.runs:
                        ZUU[s0:s0 + l0, s1:s1 + l1] = PZ[d0:d0 + l0, d1:d1 + l1]
            par.pend -= 1
            if par.pend == 0:
                par.Z = None
        inv = nd.invFF
        X = nd.MFU                                    # f x u, = invFF @ MFU from the forward pass
        mm(-X, ZUU, out=Z[:f, f:])                    # ZFU = -X @ ZUU
        T = ZUU @ nd.MUF
        neg(T, out=T)
        ZUF = Z[f:, :f]
        mm(T, inv, out=ZUF)                           # ZUF = -(ZUU @ MUF) @ inv
        T2 = X @ ZUF
        sub(inv, T2, out=Z[:f, :f])                   # ZFF = inv - X @ ZUF
        nd.invFF = None; nd.MFU = None; nd.MUF = None
        if nd.children:
            nd.Z = Z
            nd.pend = len(nd.children)
        else:
            sel = pair_sel[nd.leaf]
            vals[sel] = Z[pair_e[sel], pair_d[sel]]
    dg = np.zeros(kw.N, dt)
    np.add.at(dg, kw.rows, phs * vals)
    g = -0.5 * (dg[0::2] + dg[1::2])
    t = np.asarray(te, float)
    corr = t + (1 - t * t) * g.real
    return 0.5 * (1 - corr), float(np.max(np.abs(g.imag))), 0.5 * logdet
