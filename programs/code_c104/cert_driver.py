"""q = .102 certificate driver (REG_q102_D6_v1 Sec. 2, 3, 4, 6): the registered stage 1, REDACTED_NAME code_r1 post3r.S3pR
(bytes unchanged) on wdcore_r.PatchR in its default frame, in certificate mode (S3P_NO_MWPM = 1, MARG ndr16), through the
engine frozen in ENGINE_SELECTED.json (activate(eng), once per process, before any patch is built):
  nd_kw_c  the registered fast path cfast.activate(trim=True): REDACTED_NAME's fastbuild + nd_kw_c (as post3rc.py / hedge-kit
           option Bc; bitwise equal to code_r1's nd_kw_fast, re-checked at (280, 419) by the V1e gate);
  code_r2  REDACTED_NAME's r2fast.activate(trim=True): fastbuild + the cskew3r marginals (nd_kw_cskew3r.py, libndkw_skew3r.so)
           + REDACTED_NAME's persistent PyMatching matcher (pmp.py, libpmp.so); deterministic, not bitwise equal to code_r1.
           With REDACTED_NAME's code_r2m (REDACTED_SHA), patch() also calls r2mem.prepare(P) (equal arrays shared read-only; every
           cskew3r plan and persistent matcher built before sample 0) and main() calls r2mem.trim() after every
           record: memory only, every output bit is code_r2's.
The sample stream is post3r.REDACTED_NAME's: default_rng(seed), E = P.sample_errors(rng, q) for s = 0 .. nsamp - 1.
One LEAN record per sample (REG Sec. 6): q, L, R, Rm, mband, type, seed (the chunk seed), s, eng, flag, long, nres, reach
(post3r's events), c0sha (sha256 of the committed C0 as uint8 bytes, the commitment hash), t_pw, maxrss_mb, and under
code_r2 rmax_w (max |r_d| of each marginal window solve, in P.spec order; a diagnostic only, never a gate).
With FULL = 1 (the pre-registered subset: chunk index = 0 mod 250) the record also holds B1-style data computed after
the decode from E, C0 and post3's stored window corrections (b1stats.py; post-processing only): F on the N_1 region
(packed), the seam-zone window disagreements with all window values, the F-cluster diameter histograms and bounding
boxes, and the window-disagreement depth histogram.
Resumes by line count (the scheduler truncates a partial last line first, cert_q/sched_q.py).  activate(), patch() and
record() are also used by cert_q/v1_final_q.py and cert_q/replay_q.py.  Run with python -I -B, PYTHONDONTWRITEBYTECODE=1.
usage: cert_driver.py q L R Rm mband nsamp seed out [deadline_epoch|-] [btype] [full 0|1] [eng nd_kw_c|code_r2]"""
import os, sys, json, time, hashlib, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
assert os.environ.get("S3P_NO_MWPM") == "1" and os.environ.get("S3P_MARG", "ndr16") == "ndr16", "certificate mode env"
assert not {"PWB_SKEW3R_LIB", "PWB_PMP_LIB"} & set(os.environ), "engine library overrides are not allowed"
ENGINES = ("nd_kw_c", "code_r2")
import numpy as np                      # noqa: E402
import post3                            # noqa: E402
from post3r import S3pR                 # noqa: E402
assert post3.MARG == "ndr16" and post3.NO_MWPM
_ACTIVE = []
RMAX = None


def activate(eng):
    global RMAX
    assert eng in ENGINES and not _ACTIVE, (eng, _ACTIVE)
    if eng == "nd_kw_c":
        import cfast
        cfast.activate(trim=True)
    else:
        import r2fast, nd_kw_cskew3r
        r2fast.activate(trim=True)
        RMAX = nd_kw_cskew3r.RMAX
    _ACTIVE.append(eng)


def patch(q, L, R, Rm, mband, btype):
    assert _ACTIVE, "activate(eng) first"
    P = S3pR(L, R, Rm, mband, q, btype)
    for w in P.windows.values():
        w["pm"] = None
    P._pm_cache.clear()
    if _ACTIVE[0] == "code_r2":
        import r2mem
        r2mem.prepare(P)
    return P


def record(P, E, q, L, R, Rm, mband, btype, seed, s):
    eng = _ACTIVE[0]
    D = P.syndrome(E)
    P.tmatch = 0.0
    if RMAX is not None:
        RMAX.clear()
    t2 = time.time()
    Cp, im = P.committed_pw(E, D)
    t3 = time.time()
    ev = P.events(E, Cp)
    rec = dict(q=q, L=L, R=R, Rm=Rm, mband=mband, type=btype, seed=seed, s=s, eng=eng, flag=bool(ev["flag"]),
               long=bool(ev["long"]), nres=int(ev["nres"]), reach=int(ev["reach"]),
               c0sha=hashlib.sha256(np.ascontiguousarray(Cp, dtype=np.uint8).tobytes()).hexdigest(),
               t_pw=round(t3 - t2, 3), maxrss_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024)
    if RMAX is not None:
        assert len(RMAX) == len(P.spec), (len(RMAX), len(P.spec))
        rec["rmax_w"] = [float(v) for v in RMAX]
    return rec, Cp, im


def main():
    q, L, R, Rm, mband = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ns, seed, out = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    deadline = float(sys.argv[9]) if len(sys.argv) > 9 and sys.argv[9] != "-" else None
    btype = sys.argv[10] if len(sys.argv) > 10 else "bulk"
    full = len(sys.argv) > 11 and sys.argv[11] == "1"
    activate(sys.argv[12] if len(sys.argv) > 12 else "nd_kw_c")
    t0 = time.time()
    P = patch(q, L, R, Rm, mband, btype)
    S = None
    if full:
        from b1stats import B1Stats, pack_ids, pack_u16
        S = B1Stats(P)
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
            rec, Cp, im = record(P, E, q, L, R, Rm, mband, btype, seed, s)
            if full:
                hu, hc, nc, bb = S.fclust(E, Cp)
                dis = S.disagree()
                sid, sval = S.seam()
                fid = S.fset(E, Cp)
                rec.update(full=True, fclust_u=hu, fclust_c=hc, ncomp=nc, bbox=bb, dis=dis, nF=int(len(fid)),
                           F=pack_ids(fid), nseam=int(len(sid)), seam_id=pack_ids(sid), seam_val=pack_u16(sval),
                           im_pw=im, t_build=round(tb, 2))
            f.write(json.dumps(rec) + "\n"); f.flush()
            if _ACTIVE[0] == "code_r2":
                import r2mem
                r2mem.trim()


if __name__ == "__main__":
    main()
