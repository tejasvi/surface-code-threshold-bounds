"""REDACTED_NAME, q = .105 S1 joint driver (REDACTED_LABEL, GO_q105_v1): one chunk of side-frame draws, one multi-target record per draw.
The frame code is s3pj.py (this folder, byte-identical to REDACTED_NAME/S/s1tree_v1/s3pj.py REDACTED_SHA, the code of REDACTED_NAME's
identity gate KILLRESULTS_S1_2a_v1).  TREE is the pinned base tree (code_c104 now, the final engine tree after REDACTED_LABEL): its
cert_driver.activate(eng) runs once per process, then r2thr's K-thread stage 1 is installed, as thr_driver does.
- Targets: an open subset of the frame's types, fixed per chunk at launch from posted decisions (the driver decides
  nothing).  L frame: L0, L1, L2, bulk (bulk at column 3); R frame: R0, R1, R2, bulk (bulk at column 6); bulk frame: bulk.
  Listed in that order.  The full side, the riderless side (no bulk), any adaptive subset and the bulk-only frame all run
  here; the union box depends on the frame only, so every subset sees the same flips for the same (frame, seed, s).
- Flips: rng = default_rng(seed); for s = 0 .. nsamp - 1, E = (rng.random(m) < q) over the frame box (wdcore's
  sample_errors), drawn for every s, skipped ones included.  Resumes by line count (a stall line counts as a line) and
  flushes every record; stops before a draw once the deadline epoch has passed.
- Record (one JSON line per draw): q, L, R, Rm, mband, frame, targets, seed, s, eng, t_pw (the whole frame decode:
  syndrome, stage 1 on the union of the targets' N_1, every target's events), maxrss_mb, frame_c0sha (sha256 of the union
  C_0 as uint8 bytes over the box) and per_target, in target order: type, flag, long, nres, reach, c0sha, rmax_w.
  c0sha is the canonical form of REDACTED_NAME's gate harness (REDACTED_NAME/S/gate_s1_2a.py REDACTED_SHA, c0sha): the C_0 edges owned
  (left / lower endpoint) by blocks of the target's N_1, as target-relative 'x,y,d' rows (x - cx L, y - cy L), sorted,
  ';'-joined, sha256 of the text.  rmax_w holds max |r_d| of the target's own windows, in its N_1 order (the single-type
  P.spec order), so it compares with a single-type record's rmax_w entry by entry.
- draw_record() is shared with s1replay.py.
usage: python -I -B s1drv.py TREE K q L R Rm mband frame targets nsamp seed out [deadline_epoch|-] [eng]
(eng default code_r2; run with S3P_NO_MWPM=1, S3P_MARG=ndr16, PYTHONDONTWRITEBYTECODE=1, BLAS threads 1)"""
import os, sys, json, time, hashlib, resource
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ORDER = {"L": ("L0", "L1", "L2", "bulk"), "R": ("R0", "R1", "R2", "bulk"), "bulk": ("bulk",)}
_STATE = {}


def parse_targets(frame, text):
    assert frame in ORDER, f"frame {frame!r}: L, R or bulk"
    t = text.split(",")
    assert t and len(set(t)) == len(t) and all(x in ORDER[frame] for x in t), (frame, text)
    assert t == [x for x in ORDER[frame] if x in t], f"targets {text!r}: list them in the frame's order {ORDER[frame]}"
    return t


def setup(tree, K, eng="code_r2"):
    """once per process: TREE's cert_driver.activate(eng), then r2thr's K-thread stage 1 (as thr_driver)"""
    assert not _STATE, "setup runs once per process"
    tree = os.path.abspath(tree)
    assert not os.path.exists(os.path.join(tree, "s3pj.py")), "TREE must not hold its own s3pj.py"
    sys.path.insert(0, tree)
    sys.path.insert(1, HERE)
    import cert_driver as cd                   # asserts the certificate-mode env and refuses library overrides
    cd.activate(eng)
    import post3, r2thr
    r2thr.install(post3, K)
    import s3pj
    assert os.path.dirname(os.path.abspath(s3pj.__file__)) == HERE
    _STATE.update(cd=cd, eng=eng, s3pj=s3pj)
    return cd


def build(q, L, R, Rm, mband, frame, targets):
    """the joint frame (S3pJ builds like cert_driver.patch: pm None, _pm_cache cleared, r2mem.prepare)"""
    return _STATE["s3pj"].S3pJ(L, R, Rm, mband, q, frame, list(targets))


def canon_c0sha(L, ex, ey, ed, C0, cx, cy, n1):
    """REDACTED_NAME's gate c0sha, vectorized: same rows, same order (lexsort on x, then y, then d), same text"""
    k = np.nonzero(C0)[0]
    bx, by = ex[k] // L, ey[k] // L
    own = np.zeros(len(k), bool)
    for (a, b) in n1:
        own |= (bx == a) & (by == b)
    k = k[own]
    x = (ex[k] - cx * L).astype(np.int64)
    y = (ey[k] - cy * L).astype(np.int64)
    d = ed[k].astype(np.int64)
    o = np.lexsort((d, y, x))
    text = ";".join(f"{a},{b},{c}" for a, b, c in zip(x[o].tolist(), y[o].tolist(), d[o].tolist()))
    return hashlib.sha256(text.encode()).hexdigest()


def draw_record(J, E, q, L, R, Rm, mband, frame, targets, seed, s):
    cd = _STATE["cd"]
    if cd.RMAX is not None:
        cd.RMAX.clear()
    J.tmatch = 0.0
    t0 = time.time()
    res = J.decode(E)
    t1 = time.time()
    C0 = res[targets[0]]["C0"]
    spec = list(J.spec)
    rm = None if cd.RMAX is None else list(cd.RMAX)
    assert rm is None or len(rm) == len(spec), (len(rm), len(spec))
    pos = {ab: i for i, ab in enumerate(spec)}
    per = []
    for t in targets:
        r, n1 = res[t], J.targets[t]["n1"]
        d = dict(type=t, flag=bool(r["flag"]), long=bool(r["long"]), nres=int(r["nres"]), reach=int(r["reach"]),
                 c0sha=canon_c0sha(L, J.ex, J.ey, J.ed, C0, r["cx"], r["cy"], n1))
        if rm is not None:
            d["rmax_w"] = [float(rm[pos[ab]]) for ab in n1]
        per.append(d)
    return dict(q=q, L=L, R=R, Rm=Rm, mband=mband, frame=frame, targets=list(targets), seed=seed, s=s, eng=_STATE["eng"],
                t_pw=round(t1 - t0, 3), maxrss_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
                frame_c0sha=hashlib.sha256(np.ascontiguousarray(C0, dtype=np.uint8).tobytes()).hexdigest(),
                per_target=per)


def main():
    a = sys.argv[1:]
    if len(a) < 12:
        sys.exit(__doc__.rsplit("usage: ", 1)[1])
    tree, K, q = a[0], int(a[1]), float(a[2])
    L, R, Rm, mband = (int(x) for x in a[3:7])
    frame = a[7]
    targets = parse_targets(frame, a[8])
    ns, seed, out = int(a[9]), int(a[10]), a[11]
    deadline = float(a[12]) if len(a) > 12 and a[12] != "-" else None
    eng = a[13] if len(a) > 13 else "code_r2"
    assert K >= 1 and ns >= 0
    setup(tree, K, eng)
    import r2mem
    J = build(q, L, R, Rm, mband, frame, targets)
    rng = np.random.default_rng(seed)
    done = sum(1 for _ in open(out)) if os.path.exists(out) else 0
    with open(out, "a") as f:
        for s in range(ns):
            E = J.sample_errors(rng, q)
            if s < done:
                continue
            if deadline and time.time() > deadline:
                break
            rec = draw_record(J, E, q, L, R, Rm, mband, frame, targets, seed, s)
            f.write(json.dumps(rec) + "\n"); f.flush()
            r2mem.trim()


if __name__ == "__main__":
    main()
