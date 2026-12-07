"""All-edge exact marginals of a RectKW window in O(n^3): multifrontal nested dissection of the Kac-Ward matrix
A = I - T Phi with dense fronts, followed by multifrontal selected inversion (Z = A^-1 on every front).

Variables are directed dual edges.  Dual vertices sit on a cell grid (plaquette (x, y) -> cell (x, y); wedges ->
cells just outside, x = -1 / nx-1 or y = -1 / ny-1).  A[d, e'] != 0 only if head(d) = tail(e') (or d = e'), so two
variables interact only through a shared cell.  Nested dissection splits rectangles of cells by lines between cell
columns/rows; the separator of a split is the set of directed edges whose two cells lie on opposite sides (edge
separator).  Leaves own their interior directed edges.  Every successor pair (d, e') shares a cell, hence lies in
the front F u U of the leaf containing that cell, so the selected inverse on leaf fronts gives every entry needed
for the marginals  <sigma sigma'>_e = t_e + (1 - t_e^2) dlnS/dt_e,  dlnS/dt_e = -(1/2) sum_{d in e+-} (Phi Z)_{dd}.
Symbolic analysis is cached on the RectKW object (same shape reused)."""
import numpy as np


class _Node:
    __slots__ = ("F", "U", "idx", "children", "parent", "a_r", "a_c", "a_e", "cpos", "upos_in_parent",
                 "invFF", "MFU", "MUF", "S", "Z", "nf")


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


def _prepare(kw, leafcells=32):
    if getattr(kw, "_nd", None) is not None and kw._nd["leafcells"] == leafcells:
        return kw._nd
    if not hasattr(kw, "_dual"):
        raise RuntimeError("RectKW lacks _dual")
    sym = _symbolic(kw, leafcells)
    nodes = sym["nodes"]
    leaves = [nd for nd in nodes if not nd.children]
    regs = _leaf_regions(kw, sym)
    assert len(regs) == len(leaves)
    # leaf index of each cell
    cell = sym["cell"]
    lid = np.full(len(cell), -1, np.int64)
    for li, (x0, x1, y0, y1) in enumerate(regs):
        sel = (cell[:, 0] >= x0) & (cell[:, 0] <= x1) & (cell[:, 1] >= y0) & (cell[:, 1] <= y1)
        lid[sel] = li
    assert np.all(lid >= 0)
    # successor pairs: d = rows, e' = cols, shared cell = head(d)
    d = kw.rows; e2 = kw.cols
    shared = sym["head"][d]
    pl = lid[shared]
    gpos_e, gpos_d = np.empty(len(d), np.int64), np.empty(len(d), np.int64)
    pos = np.full(kw.N, -1, np.int64)
    for li, nd in enumerate(leaves):
        sel = np.nonzero(pl == li)[0]
        pos[nd.idx] = np.arange(len(nd.idx))
        gpos_e[sel] = pos[e2[sel]]; gpos_d[sel] = pos[d[sel]]
        assert np.all(gpos_e[sel] >= 0) and np.all(gpos_d[sel] >= 0)
        pos[nd.idx] = -1
    sym["leaves"] = leaves
    sym["pair_leaf"] = pl; sym["pair_e"] = gpos_e; sym["pair_d"] = gpos_d
    kw._nd = sym
    return sym


def nd_marginals(kw, te, leafcells=32, want_logdet=True, real=False):
    """P(z_e = 1) for every edge of the RectKW model with couplings te; also returns max |Im g| and ln S (ln S only if
    want_logdet; the marginals are bitwise identical either way).  X = invFF @ MFU is computed once in the forward
    pass and reused in the backward pass (same operation, same bits).
    real=True: the same computation on the gauge-equivalent REAL matrix I - T Phi_real (kw.ph_real = +-1), in float64
    (half the memory, about a quarter of the flops); |Im g| is then 0 by construction."""
    sym = _prepare(kw, leafcells)
    nodes = sym["nodes"]
    tdir = np.repeat(np.asarray(te, float), 2)
    dt = np.float64 if real else np.complex128
    phs = kw.ph_real if real else kw.ph
    offv = -tdir[kw.rows] * phs                    # A[d, e'] = -t_d ph(d, e')
    logdet = 0.0 + 0.0j
    # forward: multifrontal LU with dense fronts
    for nd in nodes:
        n = len(nd.idx); f = nd.nf
        M = np.zeros((n, n), dt)
        diag = nd.a_e < 0
        M[nd.a_r[diag], nd.a_c[diag]] += 1.0
        od = ~diag
        M[nd.a_r[od], nd.a_c[od]] += offv[nd.a_e[od]]
        for ch in nd.children:
            p = ch.upos_in_parent
            M[np.ix_(p, p)] += ch.S
            ch.S = None
        if f:
            MFF = M[:f, :f]
            if want_logdet:
                sign, ld = np.linalg.slogdet(MFF)
                logdet += ld + np.log(complex(sign))
            inv = np.linalg.inv(MFF)
            nd.invFF = inv
            nd.MUF = M[f:, :f].copy()                 # a copy, so that the front M is freed after this step
            nd.MFU = inv @ M[:f, f:]                  # stores X = invFF @ MFU
            nd.S = M[f:, f:] - nd.MUF @ nd.MFU
        else:
            nd.invFF = np.zeros((0, 0), dt)
            nd.MFU = M[:0, :]; nd.MUF = M[:, :0]
            nd.S = M
    # backward: selected inversion (root first); a node's Z is freed once both children have read it; leaves gather
    # their marginal entries immediately
    leaf_index = {id(nd): li for li, nd in enumerate(sym["leaves"])}
    vals = np.empty(len(kw.rows), dt)
    pl = sym["pair_leaf"]
    if "pair_sel" not in sym:
        sym["pair_sel"] = [np.nonzero(pl == li)[0] for li in range(len(sym["leaves"]))]
    pending = {}
    for nd in reversed(nodes):
        f = nd.nf; n = len(nd.idx)
        if nd.parent is None:
            ZUU = np.zeros((0, 0), dt)
        else:
            p = nd.upos_in_parent
            ZUU = nd.parent.Z[np.ix_(p, p)]
            pending[id(nd.parent)] -= 1
            if pending[id(nd.parent)] == 0:
                nd.parent.Z = None
        inv = nd.invFF
        X = nd.MFU                                    # f x u, = invFF @ MFU from the forward pass
        ZFU = -X @ ZUU
        ZUF = -(ZUU @ nd.MUF) @ inv
        ZFF = inv - X @ ZUF
        nd.invFF = None; nd.MFU = None; nd.MUF = None
        if nd.children:
            Z = np.empty((n, n), dt)
            Z[:f, :f] = ZFF; Z[:f, f:] = ZFU; Z[f:, :f] = ZUF; Z[f:, f:] = ZUU
            nd.Z = Z
            pending[id(nd)] = len(nd.children)
        else:
            sel = sym["pair_sel"][leaf_index[id(nd)]]
            pe, pd = sym["pair_e"][sel], sym["pair_d"][sel]
            Z = np.empty((n, n), dt)
            Z[:f, :f] = ZFF; Z[:f, f:] = ZFU; Z[f:, :f] = ZUF; Z[f:, f:] = ZUU
            vals[sel] = Z[pe, pd]
    dg = np.zeros(kw.N, dt)
    np.add.at(dg, kw.rows, phs * vals)
    g = -0.5 * (dg[0::2] + dg[1::2])
    t = np.asarray(te, float)
    corr = t + (1 - t * t) * g.real
    return 0.5 * (1 - corr), float(np.max(np.abs(g.imag))), 0.5 * logdet
