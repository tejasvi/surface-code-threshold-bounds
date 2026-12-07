"""REDACTED_NAME nd_kw_skew, tier T2 (numerically validated, not bitwise): the nested-dissection engine on the real
SKEW-SYMMETRIC form of the Kac-Ward matrix.

REDACTED_NAME's real gauge gives A' = I - T Phi' (Phi' = kw.ph_real = +-1).  With J the edge reversal d <-> d^1 and signs
sigma_d (sigma_{d^1} = -sigma_d), K = Sigma J A' T is exactly skew-symmetric (an_skew.py), and A'^-1 = T K^-1 Sigma J,
so the entries the marginals need are  (A'^-1)[e', d] = t_e' sigma_{d^1} (K^-1)[e', d^1]  for successor pairs (d, e')
(e' and d^1 both leave the cell head(d), so they lie in the same leaf front).  K has the same locality as A' (two
directed edges interact only through a shared cell), so the same elimination tree applies.  The multifrontal LU and
selected inversion then need half the work and storage:
  forward:  X = inv(K_FF) K_FU,  S = K_UU + K_FU^T X  (skew: only the upper triangle is computed, by column blocks;
            the lower triangle is its negative transpose),  stored: inv, X  (no K_UF);
  backward: Z_FU = -X Z_UU,  Z_UF = -Z_FU^T (no product),  Z_FF = inv + X Z_FU^T (upper triangle by blocks, mirrored).
The symbolic tree, setup and helpers are nd_kw_fast's.  API: nd_marginals(kw, te, leafcells=16, want_logdet=True,
real=True) -> (P(z_e = 1), 0.0, ln S); real must be True (the skew form exists for the real gauge)."""
import numpy as np
import nd_kw_fast as base

BLOCK_MIN = 192          # products with an output side below this are computed in full (then antisymmetrised)
NBLK = 6                 # column blocks for the upper-triangle products
ANTISYM_INV = True       # antisymmetrise inv(K_FF) too


def _sigma(kw, sym):
    """sigma_d = +1 if the direction angle of d is <= 0 else -1 (half-angle gauge D_d = exp(i a_d / 2): D_{d^1} =
    +-i D_d); checked against every successor-pair constraint sigma_{d^1} sigma_e' = -Phi'[d,e'] Phi'[e'^1, d^1]."""
    tail, head = sym["tail"], sym["head"]
    vec = kw.coords[head] - kw.coords[tail]
    ang = np.arctan2(vec[:, 1], vec[:, 0])
    sig = np.where(ang <= 0, 1.0, -1.0)
    N = kw.N
    key = kw.rows.astype(np.int64) * N + kw.cols
    order = np.argsort(key)
    rkey = (kw.cols ^ 1).astype(np.int64) * N + (kw.rows ^ 1)        # the pair (e'^1, d^1)
    pos = np.searchsorted(key[order], rkey)
    assert np.all(key[order][pos] == rkey), "reverse successor pair missing"
    rev = order[pos]
    lhs = sig[kw.rows ^ 1] * sig[kw.cols]
    rhs = -kw.ph_real * kw.ph_real[rev]
    if not np.all(lhs == rhs):
        sig = -sig if np.all(-lhs == rhs) else None
    assert sig is not None and np.all(sig[np.arange(N) ^ 1] == -sig), "no consistent skew signs"
    return sig


def _prepare(kw, leafcells):
    sym = base._prepare(kw, leafcells)
    if "skew" in sym:
        return sym
    nodes, node_of = sym["nodes"], sym["node_of"]
    N = kw.N
    sig = _sigma(kw, sym)
    # K entries: (a, a^1) for every a, and (d^1, e') for every successor pair k = (d, e')
    ar = np.arange(N)
    er = np.concatenate([ar, kw.rows ^ 1]); ec = np.concatenate([ar ^ 1, kw.cols])
    eid = np.concatenate([-1 - ar, np.arange(len(kw.rows))])         # < 0: (a, a^1) entry of a = -1 - eid
    owner = np.minimum(node_of[er], node_of[ec])
    order = np.argsort(owner, kind="stable")
    bnd = np.searchsorted(owner[order], np.arange(len(nodes) + 1))
    pos = np.full(N, -1, np.int64)
    sk = []
    for k, nd in enumerate(nodes):
        n = len(nd.idx)
        pos[nd.idx] = np.arange(n)
        sel = order[bnd[k]:bnd[k + 1]]
        r, c = pos[er[sel]], pos[ec[sel]]
        assert np.all(r >= 0) and np.all(c >= 0), "K entry outside its front"
        e = eid[sel]
        idg = e < 0
        sk.append((r[idg] * n + c[idg], -1 - e[idg], r[~idg] * n + c[~idg], e[~idg]))
        pos[nd.idx] = -1
    # leaf positions of (e', d^1) for every successor pair
    pe2 = np.empty(len(kw.rows), np.int64); pd1 = np.empty(len(kw.rows), np.int64)
    for li, nd in enumerate(sym["leaves"]):
        sel = sym["pair_sel"][li]
        pos[nd.idx] = np.arange(len(nd.idx))
        pe2[sel] = pos[kw.cols[sel]]; pd1[sel] = pos[kw.rows[sel] ^ 1]
        assert np.all(pe2[sel] >= 0) and np.all(pd1[sel] >= 0), "pair outside its leaf front"
        pos[nd.idx] = -1
    sym["skew"] = dict(sig=sig, ent=sk, pe2=pe2, pd1=pd1, sig_d1=sig[kw.rows ^ 1])
    return sym


def _antisym(B):
    """B <- (B - B^T) / 2 in place (B square): exactly skew-symmetric (zero diagonal).  Keeping every Schur
    complement and inverse block exactly skew is needed for stability (test_t2s: without it the error grows with n)."""
    T = B.T.copy()
    np.subtract(B, T, out=B)
    B *= 0.5


def _skew_prod(A, B, C, out):
    """out = C + A @ B for a result that is skew-symmetric in exact arithmetic, returned exactly skew.  Small: the full
    product, antisymmetrised.  Side >= BLOCK_MIN: column blocks j compute rows [0, c1_j) only (upper part and the
    diagonal block, antisymmetrised); every block below the diagonal is minus the transpose of its mirror image:
    about (1 + 1/NBLK)/2 of the work."""
    m = out.shape[0]
    if m < BLOCK_MIN:
        np.matmul(A, B, out=out)
        if C is not None:
            out += C
        _antisym(out)
        return out
    edges = np.linspace(0, m, NBLK + 1).astype(np.int64)
    for j in range(NBLK):
        c0, c1 = int(edges[j]), int(edges[j + 1])
        blk = out[:c1, c0:c1]
        np.matmul(A[:c1], B[:, c0:c1], out=blk)
        if C is not None:
            blk += C[:c1, c0:c1]
        _antisym(out[c0:c1, c0:c1])
    for j in range(1, NBLK):
        c0, c1 = int(edges[j]), int(edges[j + 1])
        np.negative(out[:c0, c0:c1].T, out=out[c0:c1, :c0])
    return out


def nd_marginals(kw, te, leafcells=16, want_logdet=True, real=True):
    if not real:
        raise ValueError("nd_kw_skew needs the real gauge")
    sym = _prepare(kw, leafcells)
    nodes = sym["nodes"]; sk = sym["skew"]
    dt = np.float64
    key = ("skew", dt)
    if key not in sym["ws"]:
        sym["ws"][key] = (np.empty(sym["maxn"] * sym["maxn"], dt), np.empty(sym["maxleaf"] * sym["maxleaf"], dt))
    ws, wz = sym["ws"][key]
    te = np.asarray(te, float)
    tdir = np.repeat(te, 2)
    sig = sk["sig"]
    vI = sig * tdir                                       # K[a, a^1] = sigma_a t_a
    vS = -sig[kw.rows ^ 1] * tdir[kw.rows] * tdir[kw.cols] * kw.ph_real     # K[d^1, e'] = -sigma_{d^1} t_d t_e' Phi'
    add = np.add
    ld = 0.0
    for nd, (flI, aI, flS, kS) in zip(nodes, sk["ent"]):
        n = len(nd.idx); f = nd.nf; u = n - f
        Mf = ws[:n * n]; Mf.fill(0); M = Mf.reshape(n, n)
        Mf[flI] += vI[aI]
        Mf[flS] += vS[kS]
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
                ld += np.linalg.slogdet(MFF)[1]
            inv = np.linalg.inv(MFF)
            if ANTISYM_INV:
                _antisym(inv)
            nd.invFF = inv
            X = inv @ M[:f, f:]                           # X = inv(K_FF) K_FU
            nd.MFU = X
            S = np.empty((u, u), dt)
            _skew_prod(M[:f, f:].T, X, M[f:, f:], S)      # S = K_UU + K_FU^T X   (K_UF = -K_FU^T)
            nd.S = S
        else:
            nd.invFF = np.zeros((0, 0), dt); nd.MFU = np.zeros((0, n), dt)
            nd.S = M.copy()
        nd.MUF = None
    vals = np.empty(len(kw.rows), dt)
    pair_sel, pe2, pd1 = sym["pair_sel"], sk["pe2"], sk["pd1"]
    for nd in reversed(nodes):
        f = nd.nf; n = len(nd.idx)
        Z = np.empty((n, n), dt) if nd.children else wz[:n * n].reshape(n, n)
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
        inv = nd.invFF; X = nd.MFU
        ZFU = Z[:f, f:]
        np.matmul(-X, ZUU, out=ZFU)                       # Z_FU = -X Z_UU
        np.negative(ZFU.T, out=Z[f:, :f])                 # Z_UF = -Z_FU^T
        _skew_prod(X, ZFU.T, inv, Z[:f, :f])              # Z_FF = inv + X Z_FU^T
        nd.invFF = None; nd.MFU = None
        if nd.children:
            nd.Z = Z
            nd.pend = len(nd.children)
        else:
            sel = pair_sel[nd.leaf]
            vals[sel] = Z[pe2[sel], pd1[sel]]
    vals *= tdir[kw.cols] * sk["sig_d1"]                  # (A'^-1)[e', d] = t_e' sigma_{d^1} (K^-1)[e', d^1]
    dg = np.zeros(kw.N, dt)
    np.add.at(dg, kw.rows, kw.ph_real * vals)
    g = -0.5 * (dg[0::2] + dg[1::2])
    corr = te + (1 - te * te) * g
    logdet = 0.5 * (ld - np.sum(np.log(np.abs(tdir)))) if want_logdet else 0.0
    return 0.5 * (1 - corr), 0.0, logdet
