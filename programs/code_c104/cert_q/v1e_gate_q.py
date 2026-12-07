"""V1e launch gate (REG_q102_D6_v1 Sec. 3, 5; if ENGINE = nd_kw_c): at the registered (q, L, R, Rm, mband), one sample
per type (seed 7771, s = 0), print per type the sha256 of every window's exact marginal array (in call order), of the
committed C0 and the events.  Run with MODE fast (code_r1 as registered: nd_kw_fast, no fast path) and with MODE c (the
registered fast path: cfast.activate(trim=True) = fastbuild + nd_kw_c), in separate processes; the gate passes iff the
two outputs are byte-identical (cert_q/v1e_box_q.sh runs one process per mode and type and compares them).
usage: v1e_gate_q.py fast|c q L R Rm mband seed [types, comma-separated; default all 7 in seed order]"""
import sys, os, hashlib, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
os.environ["S3P_NO_MWPM"] = "1"
mode = sys.argv[1]
assert mode in ("fast", "c")
if mode == "c":
    import cfast
    cfast.activate(trim=True)
import numpy as np                      # noqa: E402
import post3                            # noqa: E402
from post3r import S3pR                 # noqa: E402
import nd_kw_fast                       # noqa: E402
assert post3.MARG == "ndr16"
if mode == "fast":
    assert post3.nd_marginals is nd_kw_fast.nd_marginals
else:
    assert post3.nd_marginals is not nd_kw_fast.nd_marginals


class Tap:
    def __init__(self, fn):
        self.fn, self.h = fn, hashlib.sha256()

    def __call__(self, *a, **k):
        r = self.fn(*a, **k)
        self.h.update(np.ascontiguousarray(r[0], dtype=np.float64).tobytes()); self.h.update(b"|")
        return r


q, L, R, Rm, mb, seed = float(sys.argv[2]), *map(int, sys.argv[3:7]), int(sys.argv[7])
for t in (sys.argv[8].split(",") if len(sys.argv) > 8 else ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]):
    P = S3pR(L, R, Rm, mb, q, t)
    for w in P.windows.values():
        w["pm"] = None
    P._pm_cache.clear()
    tap = Tap(post3.nd_marginals)
    post3.nd_marginals = tap
    rng = np.random.default_rng(seed)
    E = P.sample_errors(rng, q)
    C, im = P.committed_pw(E, P.syndrome(E))
    post3.nd_marginals = tap.fn
    print(t, 0, tap.h.hexdigest(), hashlib.sha256(np.ascontiguousarray(C, dtype=np.uint8).tobytes()).hexdigest(),
          json.dumps(P.events(E, C), sort_keys=True), flush=True)
