"""Record loop of the R >= L drivers with extended records (code_r2's certificate driver post3r2.py and the nd_kw_c
comparison driver post3rc_v.py): post3r.main()'s loop (same build, error stream, deadline and resume rule), and per
sample the fields of post3r.py's record plus
  eng     the engine label;
  c0sha   sha256[:16] of the committed correction C0 (uint8 per patch edge; = REDACTED_NAME's PWB_CHASH hash);
  wsha    sha256[:16] of each window's stage-1 output (its matched edge ids as int64), in N_1(c) order;
  rmax_w  max |r_d| of each window's marginal solve, in N_1(c) order (code_r2 only; a diagnostic, never a gate).
The engine must be activated before main() is called.
REDACTED_NAME code_r2m: main() takes two optional hooks, prepare(P) after the S3pR build (before the error stream starts) and
after_record() after each record is written; post3r2.py passes r2mem.prepare and r2mem.trim (memory reductions A and
B).  Without hooks main() is code_r2's loop unchanged."""
import os, sys, json, time, hashlib
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import post3
from post3 import PostPatch
from post3r import S3pR


def sha16(a):
    return hashlib.sha256(np.ascontiguousarray(a).tobytes()).hexdigest()[:16]


def main(eng, rlist=None, prepare=None, after_record=None):
    q, L, R, Rm, mband = float(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    ns, seed, out = int(sys.argv[6]), int(sys.argv[7]), sys.argv[8]
    deadline = float(sys.argv[9]) if len(sys.argv) > 9 and sys.argv[9] != "-" else None
    btype = sys.argv[10] if len(sys.argv) > 10 else "bulk"
    t0 = time.time()
    P = S3pR(L, R, Rm, mband, q, btype)
    if post3.NO_MWPM:
        for w in P.windows.values():
            w["pm"] = None
        P._pm_cache.clear()
    if prepare is not None:
        prepare(P)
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
            Cm = None if post3.NO_MWPM else PostPatch.committed(P, E, "mwpm")[0]
            t2 = time.time()
            D = P.syndrome(E)
            P.tmatch = 0.0
            if rlist is not None:
                rlist.clear()
            Cp, im = P.committed_pw(E, D)
            t3 = time.time()
            if rlist is not None:
                assert len(rlist) == len(P.spec), (len(rlist), len(P.spec))
            rec = dict(q=q, L=L, R=R, Rm=Rm, mband=mband, seed=seed, s=s, marg=post3.MARG, btype=btype,
                       mwpm=None if Cm is None else P.events(E, Cm), pw=P.events(E, Cp),
                       same=None if Cm is None else bool(np.array_equal(Cm, Cp)), im_pw=im, tmatch=round(P.tmatch, 4),
                       t_mwpm=round(t2 - t1, 3), t_pw=round(t3 - t2, 3), eng=eng, c0sha=sha16(Cp),
                       wsha=[sha16(np.asarray(P.last_outs[k], np.int64)) for k in P.n1],
                       rmax_w=None if rlist is None else [float(v) for v in rlist])
            f.write(json.dumps(rec) + "\n"); f.flush()
            if after_record is not None:
                after_record()
    print(f"{eng} q={q} L={L} R={R} Rm={Rm} mband={mband} {btype}: build {tb:.1f}s", flush=True)
