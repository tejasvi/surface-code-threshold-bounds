"""One sample of the V4 check (fullcode_pw_r.py: the full S3' decoder on a planar code of NX x NY blocks vs the sampler's
block events) for the stall gate of the q = .102 certificate (REDACTED_NAME, 30 Oct; cert_q/stall_gate_q.sh).  The stream is
fullcode_pw_r.py's: default_rng(seed), E = (rng.random(m) < q) for s = 0, 1, ...; samples before K are drawn and
skipped, sample K is decoded.  ENG c: as vrun_c.py T (fast path; the full decoder's own stage 1 is nd_kw_fast, bitwise
nd_kw_c); ENG r2: as vrun_r2.py T (code_r2's engine, also for the full decoder's stage 1).  Prints, flushed, one line per
phase (setup, full decode, sampler comparisons) with its time, then the result line.  SIGUSR1 dumps every thread's stack
to stdout (faulthandler; the stall gate sends it at the cap, then SIGKILL): which phase and function stalled.
usage: v4_one_q.py c|r2 q L R Rm mband NX NY seed K"""
import sys, os, time, signal, faulthandler
faulthandler.register(signal.SIGUSR1, file=sys.stdout, all_threads=True)
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
eng = sys.argv[1]
assert eng in ("c", "r2")
if eng == "c":
    import cfast
    cfast.activate(trim=True)
else:
    import r2fast, nd_kw_fast, nd_kw_cskew3r
    r2fast.activate(trim=True)
    nd_kw_fast.nd_marginals = nd_kw_cskew3r.nd_marginals
import math                                 # noqa: E402
import numpy as np                          # noqa: E402
import fullcode_pw_r as V4                  # noqa: E402
q, L, R, Rm, mb, nx, ny, seed, k = float(sys.argv[2]), *map(int, sys.argv[3:8]), int(sys.argv[8]), int(sys.argv[9]), int(sys.argv[10])
t0 = time.time()
code = V4.CodePW(L, nx, ny)
code.setup_pw(R, Rm, mb, q)
eidx = {(int(x), int(y), int(d)): j for j, (x, y, d) in enumerate(zip(code.ex, code.ey, code.edir)) if d < 2}
K = math.ceil((R + 1) / L)
btype_of = lambda a: f"L{a}" if a <= K else (f"R{nx - 1 - a}" if a >= nx - 1 - K else "bulk")
types = {}
for a in range(nx):
    if btype_of(a) not in types:
        types[btype_of(a)] = V4.S3p(L, R, Rm, mb, q, btype_of(a))
rng = np.random.default_rng(seed)
for s in range(k + 1):
    E = (rng.random(code.m) < q).astype(np.uint8)
print(f"setup {time.time() - t0:.1f} s", flush=True)
t1 = time.time()
syn = code.boundary(E)
C0, C = code.decode_pw(syn, E)
invalid = int(not np.array_equal(code.boundary(C), syn))
print(f"full decode {time.time() - t1:.1f} s", flush=True)
t2 = time.time()
mism = nblk = 0
for b in range(K + 1, ny - K - 1):
    for a in range(nx):
        ev_full = code.block_events(E, C0, syn, a * ny + b)
        P = types[btype_of(a)]
        sx, sy = (a - P.cx) * L, (b - P.cy) * L
        Ep = np.array([E[eidx[(int(x) + sx, int(y) + sy, int(d))]] if (int(x) + sx, int(y) + sy, int(d)) in eidx else 0
                       for x, y, d in zip(P.ex, P.ey, P.ed)], np.uint8)
        Cp, _ = P.committed_pw(Ep, P.syndrome(Ep))
        ev_s = P.events(Ep, Cp)
        key = lambda e: (e["flag"], e["long"], e["nres"], e["reach"])
        nblk += 1; mism += key(ev_full) != key(ev_s)
print(f"sampler comparisons {time.time() - t2:.1f} s", flush=True)
print(f"V4 one sample eng {eng} q={q} L={L} R={R} {nx}x{ny} seed {seed} sample {k}: block-event mismatches {mism} of {nblk}; "
      f"invalid {invalid}; total {time.time() - t0:.1f} s", flush=True)
