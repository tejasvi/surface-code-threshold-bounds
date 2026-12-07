"""REDACTED_NAME fastbuild: the per-process S3p build of REDACTED_NAME's post3 with the Python loops vectorised, producing the SAME
arrays (checked field by field by test_fastbuild.py):
  RectKW.__init__ (dual_rect): edge numbering, perimeter, cell coordinates and dual endpoints without per-edge loops;
  Patch._window (wdcore): window vertices, candidate edges (same lexicographic order), fids and nn by array
      operations; the plain-S3 PyMatching graph is built by REDACTED_NAME's own code, and skipped in certificate mode
      (S3P_NO_MWPM=1), where post3 discards it anyway;
  S3p._mwindow / S3p._spec (post3): cut multiplicities, H, midx, mmul, band, inner/cut maps by array operations;
  WindowSampler.reference (dual_rect; post3's per-window canonical gauge chain, every sample): cumulative counts
      instead of one path loop per odd vertex.
apply(dual_rect, wdcore, post3) patches the classes in place (call before constructing S3p)."""
import os
import numpy as np
import scipy.sparse as sp

_ORIG = {}


def rectkw_init(self, nx, ny):
    assert nx >= 2 and ny >= 2
    self.nx, self.ny = nx, ny
    X, Y = np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij")
    hh = (X < nx - 1).ravel(); hv = (Y < ny - 1).ravel()             # per vertex (x, y) in x-major order: h then v
    cnt = hh.astype(np.int64) + hv
    start = np.cumsum(cnt) - cnt
    self.hidx = np.where(hh, start, -1).reshape(nx, ny).astype(np.int64)
    self.vidx = np.where(hv, start + hh, -1).reshape(nx, ny).astype(np.int64)
    mb = int(cnt.sum())
    vid = (X * ny + Y).ravel()
    eu = np.empty(mb, np.int64); ev = np.empty(mb, np.int64)
    eu[start[hh]] = vid[hh]; ev[start[hh]] = vid[hh] + ny
    eu[start[hv] + hh[hv]] = vid[hv]; ev[start[hv] + hh[hv]] = vid[hv] + 1
    self.mb = mb
    self.eu, self.ev = eu, ev
    # perimeter edges, counterclockwise from (0, 0): p = first endpoint, q = second
    xb = np.arange(nx - 1); yr = np.arange(ny - 1); xt = np.arange(nx - 1, 0, -1); yl = np.arange(ny - 1, 0, -1)
    px = np.concatenate([xb, np.full(ny - 1, nx - 1), xt, np.zeros(ny - 1, np.int64)])
    py = np.concatenate([np.zeros(nx - 1, np.int64), yr, np.full(nx - 1, ny - 1), yl])
    qx = np.concatenate([xb + 1, np.full(ny - 1, nx - 1), xt - 1, np.zeros(ny - 1, np.int64)])
    qy = np.concatenate([np.zeros(nx - 1, np.int64), yr + 1, np.full(nx - 1, ny - 1), yl - 1])
    P = len(px)
    self.P = P
    self.pvx = px.astype(np.int64); self.pvy = py.astype(np.int64)
    self.pidx = np.full((nx, ny), -1, np.int64)
    self.pidx[self.pvx, self.pvy] = np.arange(P)
    self.m = self.mb + self.P
    nsq = (nx - 1) * (ny - 1)
    SX, SY = np.meshgrid(np.arange(nx - 1), np.arange(ny - 1), indexing="ij")
    sqc = np.stack([SX.ravel() + .5, SY.ravel() + .5], axis=1)
    side = np.concatenate([np.zeros(nx - 1, np.int64), np.ones(ny - 1, np.int64), np.full(nx - 1, 2), np.full(ny - 1, 3)])
    ox = np.array([0.0, .5, 0.0, -.5])[side]; oy = np.array([-.5, 0.0, .5, 0.0])[side]
    wc = np.stack([(px + qx) / 2 + ox, (py + qy) / 2 + oy], axis=1)
    coords = np.concatenate([sqc, wc])
    self.Nf = len(coords)
    # dual endpoints of every bulk edge: the two cells on either side (a wedge where the edge is on the perimeter)
    x0 = eu // ny; y0 = eu % ny; x1 = ev // ny; y1 = ev % ny
    hor = y0 == y1
    sq = lambda x, y: x * (ny - 1) + y
    # perimeter index of a boundary edge (the wedge is nsq + i)
    bot = nsq + x0; top = nsq + (nx - 1) + (ny - 1) + (nx - 2 - x0)
    rgt = nsq + (nx - 1) + y0; lft = nsq + 2 * (nx - 1) + (ny - 1) + (ny - 2 - y0)
    a = np.where(hor, np.where(y0 >= 1, sq(x0, y0 - 1), bot), np.where(x0 >= 1, sq(x0 - 1, y0), lft))
    b = np.where(hor, np.where(y0 <= ny - 2, sq(x0, y0), top), np.where(x0 <= nx - 2, sq(x0, y0), rgt))
    i = np.arange(P)
    dual = np.concatenate([np.stack([a, b], axis=1), np.stack([nsq + (i - 1) % P, nsq + i], axis=1)]).astype(np.int64)
    self.coords = np.array(coords, float)
    self._dual = dual
    m2 = 2 * self.m
    tail = np.empty(m2, np.int64); head = np.empty(m2, np.int64)
    tail[0::2] = dual[:, 0]; head[0::2] = dual[:, 1]; tail[1::2] = dual[:, 1]; head[1::2] = dual[:, 0]
    vec = self.coords[head] - self.coords[tail]
    ang = np.arctan2(vec[:, 1], vec[:, 0])
    order = np.argsort(tail, kind="stable")
    starts = np.searchsorted(tail[order], np.arange(self.Nf + 1))
    deg = starts[1:] - starts[:-1]
    cnt2 = deg[head]
    rows = np.repeat(np.arange(m2), cnt2)
    offs = np.arange(len(rows)) - np.repeat(np.cumsum(cnt2) - cnt2, cnt2)
    cols = order[starts[head][rows] + offs]
    keep = cols != (rows ^ 1)
    rows, cols = rows[keep], cols[keep]
    th = (ang[cols] - ang[rows] + np.pi) % (2 * np.pi) - np.pi
    if _TRIM[0]:
        self.rows, self.cols, self.ph, self.Phi = rows, cols, None, None
    else:
        self.rows, self.cols, self.ph = rows, cols, np.exp(0.5j * th)
        self.Phi = sp.csr_matrix((self.ph, (self.rows, self.cols)), shape=(m2, m2))
    self.N = m2
    mwrap = np.rint((th - (ang[cols] - ang[rows])) / (2 * np.pi)).astype(np.int64)
    self.ph_real = np.where(mwrap % 2 == 0, 1.0, -1.0)


def patch_window(self, a, b):
    """wdcore.Patch._window, vectorised (same vx, vy, nn, fids, nv; pm from REDACTED_NAME's code unless certificate mode)."""
    if os.environ.get("S3P_NO_MWPM", "0") != "1":
        return _ORIG["window"](self, a, b)                 # REDACTED_NAME's construction (builds the plain-S3 graph)
    L, R = self.L, self.R
    x0, y0 = a * L, b * L
    wx = np.arange(x0 - R, x0 + L + R)
    wx = wx[self.in_code(wx)]
    wy = np.arange(y0 - R, y0 + L + R)
    X, Y = np.meshgrid(wx, wy, indexing="ij")
    vx, vy = X.ravel(), Y.ravel()
    nv = len(vx)
    wx0, wx1, wy0, wy1 = int(wx.min()), int(wx.max()), int(wy.min()), int(wy.max())
    CX, CY, CD = np.meshgrid(np.arange(wx0 - 1, wx1 + 1), np.arange(wy0 - 1, wy1 + 1), np.arange(2), indexing="ij")
    cx, cy, cd = CX.ravel(), CY.ravel(), CD.ravel()
    vxe = cx + (cd == 0); vye = cy + (cd == 1)
    inu = (cx >= wx0) & (cx <= wx1) & (cy >= wy0) & (cy <= wy1)
    inv_ = (vxe >= wx0) & (vxe <= wx1) & (vye >= wy0) & (vye <= wy1)
    keep = (inu | inv_) & self.in_code(cx) & self.in_code(vxe)
    cx, cy, cd, inu, inv_ = cx[keep], cy[keep], cd[keep], inu[keep], inv_[keep]
    fids = np.empty(len(cx), np.int64)
    h = cd == 0
    fids[h] = self.hidx[cx[h] - self.x_lo, cy[h] - self.y_lo]
    fids[~h] = self.vidx[cx[~h] - self.x_lo, cy[~h] - self.y_lo]
    nn = nv + int(np.sum(~(inu & inv_)))
    return dict(pm=None, vx=vx - self.x_lo, vy=vy - self.y_lo, nn=nn, fids=fids, nv=nv)


def s3p_mwindow(self, a, b):
    L, Rm = self.L, self.Rm
    x0, x1 = a * L - Rm, a * L + L + Rm
    if self.xmin is not None:
        x0 = max(x0, self.xmin)
    if self.xmax is not None:
        x1 = min(x1, self.xmax)
    y0, y1 = b * L - Rm, b * L + L + Rm
    nx, ny = x1 - x0, y1 - y0
    if (nx, ny) not in self.kwcache:
        self.kwcache[(nx, ny)] = self._RectKW(nx, ny)
    kw = self.kwcache[(nx, ny)]
    cm = np.zeros((nx, ny), np.int64)
    gx, gy = kw.pvx + x0, kw.pvy + y0
    cnt = np.zeros(kw.P, np.int64)
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        hx, hy = gx + dx, gy + dy
        outside = ~((x0 <= hx) & (hx < x1) & (y0 <= hy) & (hy < y1))
        incode = np.ones(kw.P, bool)
        if self.xmin is not None:
            incode &= hx >= self.xmin
        if self.xmax is not None:
            incode &= hx < self.xmax
        cnt += (outside & incode)
    cm[kw.pvx, kw.pvy] += cnt
    return kw, cm, x0, y0


def s3p_spec(self, a, b):
    L = self.L
    kw, cmw, ox, oy = self._mwindow(a, b)
    nmx, nmy = kw.nx, kw.ny
    win = self.windows[(a, b)]
    fids = win["fids"]
    nv = win["nv"]
    nodeid = np.full((self.nxp + 1, self.nyp + 1), -1, np.int64)
    nodeid[win["vx"], win["vy"]] = np.arange(nv)
    x = self.ex[fids] - self.x_lo; y = self.ey[fids] - self.y_lo; d = self.ed[fids]
    xv = x + (d == 0); yv = y + (d == 1)
    nu = nodeid[x, y]; nvv = nodeid[xv, yv]
    J = np.arange(len(fids))
    rr = np.stack([nu, nvv], axis=1).ravel(); cc = np.stack([J, J], axis=1).ravel()
    ok = rr >= 0
    rows, cols = rr[ok], cc[ok]
    H = sp.csc_matrix((np.ones(len(rows), np.uint8), (rows, cols)), shape=(nv, len(fids)))
    gx, gy = self.ex[fids], self.ey[fids]
    gxx, gyy = gx + (d == 0), gy + (d == 1)
    bx0, bx1, by0, by1 = a * L, a * L + L - 1, b * L, b * L + L - 1
    dist = lambda px, py: np.maximum(np.maximum(np.maximum(bx0 - px, px - bx1), 0), np.maximum(np.maximum(by0 - py, py - by1), 0))
    band = np.maximum(dist(gx, gy), dist(gxx, gyy)) <= self.mband
    lux, luy, lvx, lvy = gx - ox, gy - oy, gxx - ox, gyy - oy
    iu = (0 <= lux) & (lux < nmx) & (0 <= luy) & (luy < nmy)
    iv = (0 <= lvx) & (lvx < nmx) & (0 <= lvy) & (lvy < nmy)
    midx = np.full(len(fids), -1, np.int64); mmul = np.zeros(len(fids), np.int64)
    both = iu & iv
    cux, cuy = np.clip(lux, 0, nmx - 1), np.clip(luy, 0, nmy - 1)
    midx[both] = np.where(d[both] == 0, kw.hidx[cux[both], cuy[both]], kw.vidx[cux[both], cuy[both]])
    one = iu ^ iv
    wxx = np.where(iu, lux, lvx)[one]; wyy = np.where(iu, luy, lvy)[one]
    midx[one] = kw.mb + kw.pidx[wxx, wyy]
    mmul[one] = cmw[wxx, wyy]
    inner_m = midx[(midx >= 0) & (midx < kw.mb)]
    inner_p = fids[(midx >= 0) & (midx < kw.mb)]
    cut_m = midx[midx >= kw.mb]; cut_p = fids[midx >= kw.mb]
    assert len(np.unique(inner_m)) == len(inner_m) == kw.mb, "marginal window must lie inside the R-window graph"
    cmp_ = cmw[kw.pvx, kw.pvy]
    assert len(cut_m) == int(cmp_.sum())
    vx, vy = win["vx"], win["vy"]
    if _TRIM[0]:                                           # index arrays only: values < 2^31
        i32 = lambda v: v.astype(np.int32)
        fids, midx, inner_m, inner_p, cut_m, cut_p, vx, vy = map(i32, (fids, midx, inner_m, inner_p, cut_m, cut_p, vx, vy))
        win["fids"], win["vx"], win["vy"] = fids, vx, vy
    return dict(H=H, fids=fids, midx=midx, mmul=mmul, band=band, inner_m=inner_m, inner_p=inner_p,
                cut_m=cut_m, cut_p=cut_p, nv=nv, vx=vx, vy=vy, kw=kw, cmp=cmp_,
                cmw=cmw, mx0=ox - self.x_lo, my0=oy - self.y_lo)


def reference_fast(self, kw, D, cm):
    """dual_rect.WindowSampler.reference (the canonical gauge chain), with the per-odd-vertex path loop of its
    'free side' branch replaced by cumulative counts (identical integer counts, hence identical parities); the other
    branches (no fully open side) call REDACTED_NAME's code."""
    nx, ny = kw.nx, kw.ny
    c0b = np.zeros(kw.mb, bool); c0c = np.zeros(kw.P, bool)
    xs, ys = np.nonzero(D)
    if len(xs) == 0:
        return c0b, c0c
    free = {"L": np.all(cm[0, :] > 0), "R": np.all(cm[nx - 1, :] > 0),
            "B": np.all(cm[:, 0] > 0), "T": np.all(cm[:, ny - 1] > 0)}
    if not any(free.values()):
        return _ORIG["reference"](self, kw, D, cm)
    dist = np.stack([xs if free["L"] else np.full(len(xs), 10 ** 9),
                     (nx - 1 - xs) if free["R"] else np.full(len(xs), 10 ** 9),
                     ys if free["B"] else np.full(len(xs), 10 ** 9),
                     (ny - 1 - ys) if free["T"] else np.full(len(xs), 10 ** 9)])
    side = np.argmin(dist, axis=0)
    A = np.zeros((4, nx, ny), np.int64)
    A[side, xs, ys] = 1
    H = np.zeros((nx, ny), np.int64); V = np.zeros((nx, ny), np.int64)
    H[:-1] += np.cumsum(A[0][::-1], axis=0)[::-1][1:]          # side L: H[0:x, y] += 1
    H[:-1] += np.cumsum(A[1], axis=0)[:-1]                       # side R: H[x:nx-1, y] += 1
    V[:, :-1] += np.cumsum(A[2][:, ::-1], axis=1)[:, ::-1][:, 1:]   # side B: V[x, 0:y] += 1
    V[:, :-1] += np.cumsum(A[3], axis=1)[:, :-1]                 # side T: V[x, y:ny-1] += 1
    endc = np.zeros((nx, ny), np.int64)
    endc[0, :] += A[0].sum(axis=0); endc[nx - 1, :] += A[1].sum(axis=0)
    endc[:, 0] += A[2].sum(axis=1); endc[:, ny - 1] += A[3].sum(axis=1)
    hm = kw.hidx >= 0; vm = kw.vidx >= 0
    c0b[kw.hidx[hm]] = (H[hm] % 2) == 1
    c0b[kw.vidx[vm]] = (V[vm] % 2) == 1
    c0c[kw.pidx[kw.pvx, kw.pvy]] = (endc[kw.pvx, kw.pvy] % 2) == 1
    assert not np.any(c0c & (cm[kw.pvx, kw.pvy] == 0))
    return c0b, c0c


_TRIM = [False]


def apply(dual_rect, wdcore, post3, trim=False):
    """patch the classes in place (idempotent); post3.RectKW is the class object post3 imported.
    trim=True (certificate mode, real gauge only) also saves memory without changing any result: RectKW skips Phi and
    the complex phases ph (unused by the real path; set to None), S3' specs keep their index arrays as int32, and
    S3p.last_w (the last sample's weights, kept for inspection) is dropped after every committed_pw."""
    if _ORIG:
        return
    _TRIM[0] = trim
    if trim:
        _ORIG["committed_pw"] = post3.S3p.committed_pw

        def committed_pw(self, E, D):
            r = _ORIG["committed_pw"](self, E, D)
            self.last_w = None
            return r
        post3.S3p.committed_pw = committed_pw
    _ORIG["rect"] = dual_rect.RectKW.__init__
    _ORIG["window"] = wdcore.Patch._window
    _ORIG["mwindow"] = post3.S3p._mwindow
    _ORIG["spec"] = post3.S3p._spec
    _ORIG["reference"] = dual_rect.WindowSampler.reference
    dual_rect.RectKW.__init__ = rectkw_init
    wdcore.Patch._window = patch_window
    post3.S3p._RectKW = post3.RectKW
    post3.S3p._mwindow = s3p_mwindow
    post3.S3p._spec = s3p_spec
    dual_rect.WindowSampler.reference = reference_fast
