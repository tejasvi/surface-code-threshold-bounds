"""S3 stage-1 block events with POSTERIOR window decisions vs the MWPM windows of the certified S3 (REDACTED_NAME wdcore,
bulk blocks).  Same patch, same errors: for each of the 9 windows of N_1(c), commit the block's own edges either from
the window MWPM (wdcore, PyMatching, weights 1 + .02 u) or by rounding the exact window posterior marginals at the
Nishimori point (uniform rate q, free cut boundary; post_window.DualWindowN) at 1/2.  bad = flagged or long (wdcore
definitions).  One JSON line per sample.
python post_s3.py q L R nsamp seed out [deadline_epoch]"""
import sys, os, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, "REDACTED_PATH/src")
from wdcore import Patch
from post_window import DualWindowN


class PostPatch(Patch):
    def __init__(self, L, R, q):
        super().__init__(L, R, "bulk")
        self.q = q
        n = L + 2 * R
        self.dw = DualWindowN(n)
        self.wmap = {}
        for (a, b) in self.n1:
            self.wmap[(a, b)] = self._post_map(a, b)

    def _post_map(self, a, b):
        L, R, n, dw = self.L, self.R, self.L + 2 * self.R, self.dw
        ox, oy = a * L - R, b * L - R                       # window origin (absolute)
        inner, outer, pedges = [], [], []                    # patch edge -> window edge (interior or merged cut)
        for k in range(self.m):
            x, y, d = int(self.ex[k]), int(self.ey[k]), int(self.ed[k])
            u = (x - ox, y - oy); v = (u[0] + 1, u[1]) if d == 0 else (u[0], u[1] + 1)
            iu = 0 <= u[0] < n and 0 <= u[1] < n; iv = 0 <= v[0] < n and 0 <= v[1] < n
            if iu and iv:
                inner.append(k); pedges.append(dw.pedge[(dw.vid(*u), dw.vid(*v))])
            elif iu or iv:
                w_ = u if iu else v
                outer.append((k, dw.pedge[(dw.vid(*w_), -1)]))
        own = [i for i, k in enumerate(inner) if self.eblk_a[k] == a and self.eblk_b[k] == b]
        return dict(inner=np.array(inner), wedge=np.array(pedges), outer=outer, own=np.array(own))

    def committed(self, E, mode):
        C0 = np.zeros(self.m, np.uint8)
        if mode == "mwpm":
            D = self.syndrome(E)
            for (a, b), win in self.windows.items():
                s = np.zeros(win["nn"], np.uint8)
                s[: win["nv"]] = D[win["vx"], win["vy"]]
                c = win["pm"].decode(s)
                k = np.nonzero(c)[0]; fid = win["fids"][k]
                own = (self.eblk_a[fid] == a) & (self.eblk_b[fid] == b)
                C0[fid[own]] ^= 1
            return C0, 0.0
        if mode == "pmatch":
            return self.committed_pmatch(E)
        imx = 0.0
        for (a, b), mp in self.wmap.items():
            c0 = np.zeros(self.dw.m, bool)
            c0[mp["wedge"]] = E[mp["inner"]].astype(bool)
            for k, we in mp["outer"]:
                if E[k]:
                    c0[we] ^= True
            P, im = self.dw.marginals(self.q, c0, mp["wedge"][mp["own"]])
            imx = max(imx, im)
            C0[mp["inner"][mp["own"]]] = (P > 0.5).astype(np.uint8)
        return C0, imx

    def committed_pmatch(self, E, mband=4):
        """posterior-reweighted matching: exact window marginals P_e on the block's own edges plus a band of width mband
        around the block; MWPM on the window with weights log((1-P)/P) (clipped to [-30, 30]) on those edges and the
        prior weight log((1-q)/q) elsewhere; commit the block's own edges."""
        import pymatching
        L, R, n, dw, q = self.L, self.R, self.L + 2 * self.R, self.dw, self.q
        wq = float(np.log((1 - q) / q))
        D = self.syndrome(E)
        C0 = np.zeros(self.m, np.uint8)
        imx = 0.0
        for (a, b), mp in self.wmap.items():
            c0 = np.zeros(dw.m, bool)
            c0[mp["wedge"]] = E[mp["inner"]].astype(bool)
            for k, we in mp["outer"]:
                if E[k]:
                    c0[we] ^= True
            if "band" not in mp:
                band = []
                for i, k in enumerate(mp["inner"]):
                    x, y, d = int(self.ex[k]), int(self.ey[k]), int(self.ed[k])
                    xx, yy = (x + 1, y) if d == 0 else (x, y + 1)
                    def dist(px, py):
                        return max(max(a * L - px, px - (a * L + L - 1), 0), max(b * L - py, py - (b * L + L - 1), 0))
                    if max(dist(x, y), dist(xx, yy)) <= mband:
                        band.append(i)
                mp["band"] = np.array(band)
            P, im = dw.marginals(q, c0, mp["wedge"][mp["band"]])
            imx = max(imx, im)
            w = np.full(len(mp["inner"]), wq)
            Pc = np.clip(P, 1e-13, 1 - 1e-13)
            w[mp["band"]] = np.clip(np.log((1 - Pc) / Pc), -30, 30)
            pm = pymatching.Matching()
            nv = n * n
            for i, k in enumerate(mp["inner"]):
                u, v = dw.pe[mp["wedge"][i]]
                pm.add_edge(u, v, weight=float(w[i]), fault_ids={i})
            nn = nv
            bn = []
            for j, (k, we) in enumerate(mp["outer"]):
                u = dw.pe[we][0]
                pm.add_edge(u, nn, weight=wq, fault_ids={len(mp["inner"]) + j}); bn.append(nn); nn += 1
            pm.set_boundary_nodes(set(bn))
            ox, oy = a * L - R, b * L - R
            s = np.zeros(nn, np.uint8)
            Dw = D[ox - self.x_lo: ox - self.x_lo + n, oy - self.y_lo: oy - self.y_lo + n]
            s[:nv] = Dw.reshape(-1)                      # vid(x, y) = x * n + y matches row-major (x, y)
            c = pm.decode(s)
            sel = np.nonzero(c[: len(mp["inner"])][mp["own"]])[0]
            C0[mp["inner"][mp["own"]][sel]] = 1
        return C0, imx

    def events(self, E, C0):
        """flag/long of the target block for a committed correction C0 (wdcore definitions)."""
        L = self.L
        D = self.syndrome(E)
        cx, cy = self.cx, self.cy
        xs = slice(cx * L - self.x_lo, cx * L + L - self.x_lo)
        ys = slice(cy * L - self.y_lo, cy * L + L - self.y_lo)
        nres = int((D ^ self.syndrome(C0))[xs, ys].sum())
        F = E ^ C0
        n1x = sorted({a for a, b in self.n1})
        X0 = n1x[0] * L - self.x_lo; X1 = (n1x[-1] + 1) * L - self.x_lo
        Y0 = (cy - 1) * L - self.y_lo; Y1 = (cy + 2) * L - self.y_lo
        h = F[: self.nh].reshape(self.nxp - 1, self.nyp)[X0:X1 - 1, Y0:Y1].astype(bool)
        v = F[self.nh:].reshape(self.nxp, self.nyp - 1)[X0:X1, Y0:Y1 - 1].astype(bool)
        Mx, My = X1 - X0, Y1 - Y0
        reach = np.zeros((Mx, My), bool)
        tx0 = cx * L - self.x_lo - X0; ty0 = cy * L - self.y_lo - Y0
        reach[tx0:tx0 + L, ty0:ty0 + L] = True
        while True:
            new = reach.copy()
            new[1:, :] |= reach[:-1, :] & h; new[:-1, :] |= reach[1:, :] & h
            new[:, 1:] |= reach[:, :-1] & v; new[:, :-1] |= reach[:, 1:] & v
            if np.array_equal(new, reach):
                break
            reach = new
        dx = np.maximum(np.maximum(tx0 - np.arange(Mx), np.arange(Mx) - (tx0 + L - 1)), 0)
        dy = np.maximum(np.maximum(ty0 - np.arange(My), np.arange(My) - (ty0 + L - 1)), 0)
        maxreach = int(np.maximum(dx[:, None], dy[None, :])[reach].max())
        return dict(flag=bool(nres > 0), long=bool(maxreach >= L), nres=nres, reach=maxreach)


def main():
    q, L, R, ns, seed, out = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    deadline = float(sys.argv[7]) if len(sys.argv) > 7 else None
    t0 = time.time()
    P = PostPatch(L, R, q)
    tb = time.time() - t0
    rng = np.random.default_rng(seed)
    done = sum(1 for _ in open(out)) if os.path.exists(out) else 0
    f = open(out, "a")
    for s in range(ns):
        E = P.sample_errors(rng, q)
        if s < done:
            continue
        if deadline and time.time() > deadline:
            break
        t1 = time.time()
        Cm, _ = P.committed(E, "mwpm")
        t2 = time.time()
        modes = os.environ.get("POST_MODES", "post,pmatch").split(",")
        rec = dict(q=q, L=L, R=R, seed=seed, s=s, mwpm=P.events(E, Cm), t_mwpm=round(t2 - t1, 3))
        for md in modes:
            t3 = time.time()
            Cp, im = P.committed(E, md)
            rec[md] = P.events(E, Cp); rec["im_" + md] = im; rec["t_" + md] = round(time.time() - t3, 3)
        f.write(json.dumps(rec) + "\n"); f.flush()
    print(f"post_s3 q={q} L={L} R={R}: build {tb:.1f}s", flush=True)


if __name__ == "__main__":
    main()
