"""q = .105 kit job list (REDACTED_NAME): the registered, launch-ordered list of chunk jobs from a FINAL JSON, in the scheduler's
line format (c105_q/sched_c105.py). The fleet queue (c105_q/assign_c105.py) deals these lines to boxes; each box
rebuilds the same list from its own FINAL, and its scheduler launches only lines of it.
Kind "single" (the characterization C2, single-type frames as in q = .104), one line per chunk c of type t:
   MEM_GB CHUNK OUT thr_driver.py . K q L R Rm mband CHUNK SEED OUT - TYPE 0 ENG     (K > 1)
   MEM_GB CHUNK OUT cert_driver.py q L R Rm mband CHUNK SEED OUT - TYPE 0 ENG         (K = 1)
  seed = seed_base + seed_step_type x i_t + c, with i_t the type's index in the FINAL's "types";
  OUT = res_c105/<file_prefix>_<type>_L<L>_R<R>_c<c:04d>.jsonl; MEM_GB = memory_max_gb[type].
Launch order (q = .104's key): increasing c / N_t as exact fractions, ties by type index, so that every type advances in
proportion to its own size.
Kind "frames" (the certificate with S1 side frames, REDACTED_NAME's s1drv/s1drv.py), one line per chunk c of frame kind k in
("bulk", "L", "R") (FINAL "frames": kind -> number of chunks; the bulk-only frames cover the bulk's n_max without riders):
   MEM_GB CHUNK OUT s1drv/s1drv.py . K q L R Rm mband KIND TARGETS CHUNK SEED OUT - ENG
  TARGETS = the kind's full ordered list (L: L0,L1,L2,bulk; R: R0,R1,R2,bulk; bulk: bulk); the keeper may deal a line with
  an ordered subset of TARGETS (accepted types dropped, the rider held back), which the box's scheduler accepts as this
  registered line; seed = seed_base + seed_step_type x i_k + c with i_k = 0, 1, 2 for bulk, L, R;
  OUT = res_c105/<file_prefix>_<kind>_c<c:05d>.jsonl; MEM_GB = memory_max_gb[kind]. Launch order: c / N_k as exact
  fractions, ties by kind index.
Asserted: Rm = R, mband = R + 1, R = 1.5L - 1, every chunk index < seed_step_type, every seed distinct, every MemoryMax
in 1..cap_gb, CHUNK >= 1, K >= 1.
usage: make_c105_jobs.py FINAL.json OUT.txt|-      (OUT is created, never overwritten; "-" writes the lines to stdout)"""
import json, sys
from fractions import Fraction

FRAME_TARGETS = {"bulk": "bulk", "L": "L0,L1,L2,bulk", "R": "R0,R1,R2,bulk"}
d = json.load(open(sys.argv[1]))
outp = sys.argv[2]
if d["kind"] == "frames":
    q, L, R, Rm, mb = float(d["q"]), int(d["L"]), int(d["R"]), int(d["Rm"]), int(d["mband"])
    ch, K, eng, pre = int(d["chunk"]), int(d["threads"]), d["engine"], d["file_prefix"]
    base, step, cap = int(d["seed_base"]), int(d["seed_step_type"]), float(d["cap_gb"])
    kinds = ["bulk", "L", "R"]
    assert Rm == R and mb == R + 1 and 2 * R == 3 * L - 2 and ch >= 1 and K >= 1, (L, R, Rm, mb, ch, K)
    N = {k: int(d["frames"][k]) for k in kinds}
    mem = {k: int(d["memory_max_gb"][k]) for k in kinds}
    assert all(1 <= N[k] <= step for k in kinds) and all(1 <= mem[k] <= cap for k in kinds), (N, mem)
    order = sorted((Fraction(c, N[k]), i, c) for i, k in enumerate(kinds) for c in range(N[k]))
    f = sys.stdout if outp == "-" else open(outp, "x")
    for _, i, c in order:
        k = kinds[i]
        out = f"res_c105/{pre}_{k}_c{c:05d}.jsonl"
        f.write(f"{mem[k]} {ch} {out} s1drv/s1drv.py . {K} {q} {L} {R} {Rm} {mb} {k} {FRAME_TARGETS[k]} {ch} "
                f"{base + step * i + c} {out} - {eng}\n")
    f.flush()
    print(f"{len(order)} frame chunks: " + ", ".join(f"{k} {N[k]}" for k in kinds) + f"; L {L} R {R}; K {K}; engine {eng}",
          file=sys.stderr if outp == "-" else sys.stdout)
    sys.exit(0)
assert d["kind"] == "single", ("kind", d["kind"])
q, L, R, Rm, mb = float(d["q"]), int(d["L"]), int(d["R"]), int(d["Rm"]), int(d["mband"])
ch, K, eng, pre = int(d["chunk"]), int(d["threads"]), d["engine"], d["file_prefix"]
base, step, cap = int(d["seed_base"]), int(d["seed_step_type"]), float(d["cap_gb"])
types = list(d["types"])
assert Rm == R and mb == R + 1 and 2 * R == 3 * L - 2 and ch >= 1 and K >= 1, (L, R, Rm, mb, ch, K)
N = {t: int(d["chunks"][t]) for t in types}
mem = {t: int(d["memory_max_gb"][t]) for t in types}
assert all(1 <= N[t] <= step for t in types) and all(1 <= mem[t] <= cap for t in types), (N, mem)
seeds = [base + step * i + c for i, t in enumerate(types) for c in range(N[t])]
assert len(set(seeds)) == len(seeds), "seeds repeat"
order = sorted((Fraction(c, N[t]), i, c) for i, t in enumerate(types) for c in range(N[t]))
drv = f"thr_driver.py . {K}" if K > 1 else "cert_driver.py"
f = sys.stdout if outp == "-" else open(outp, "x")                 # "-": the lines to stdout, the summary to stderr
for _, i, c in order:
    t = types[i]
    out = f"res_c105/{pre}_{t}_L{L}_R{R}_c{c:04d}.jsonl"
    f.write(f"{mem[t]} {ch} {out} {drv} {q} {L} {R} {Rm} {mb} {ch} {base + step * i + c} {out} - {t} 0 {eng}\n")
f.flush()
print(f"{len(order)} chunks: " + ", ".join(f"{t} {N[t]}" for t in types) + f"; L {L} R {R}; K {K}; engine {eng}",
      file=sys.stderr if outp == "-" else sys.stdout)
