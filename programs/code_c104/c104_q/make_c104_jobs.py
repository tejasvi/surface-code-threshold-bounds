"""q = .104 certificate job list (REDACTED_NAME's REG_q104 Sec. 4 and 6; the Stage 2 job maker s2_q/make_s2_jobs.py at the one
registered point, with each type's own chunk range and the certificate's seed rule): one line per chunk in the
scheduler's format (c104_q/sched_c104.py),
   MEM_GB CHUNK OUT thr_driver.py . K q L R Rm mband CHUNK SEED OUT - TYPE 0 code_r2      (threads K > 1)
   MEM_GB CHUNK OUT cert_driver.py q L R Rm mband CHUNK SEED OUT - TYPE 0 code_r2          (threads 1)
for every type t of the design (index i_t in the seed order bulk, L0, L1, L2, R0, R1, R2) and chunk c in its range
[0, n_max_t / CHUNK):
  seed = seed_base + seed_step_type x i_t + c   (REG Sec. 4: seed_base + 10^6 x i_t + chunk),
  output res_c104/c104_<t>_c<c:05d>.jsonl, lean records only (FULL 0), MEM_GB = the design's memory_max_gb[t] (from the
  C-G6@L verdict).
The fixed launch order (REG Sec. 6, "launch order interleaves the seven types chunk by chunk, so every type advances
toward its looks together"): increasing key c / n_t, compared exactly (fractions), n_t = the type's chunk count, ties by
type index; so every type reaches its look boundaries (the same fractions 1/2, 3/4, 1 of n_max_t) at the same place in
the list.  With NB, B and OUTBOX, also box B's share in the same order: job j of the ordered list (j = 0, 1, ...) goes to
box j mod NB.  Asserted: R = 3L/2 - 1, Rm = R, mband = R + 1, engine code_r2, seven distinct types, every chunk count
n_max_t / CHUNK whole, every chunk below seed_step_type (so the seven seed ranges are disjoint) and every seed distinct.
usage: make_c104_jobs.py DESIGN.json out.txt [NB B OUTBOX]"""
import sys, os, json
from fractions import Fraction

d = json.load(open(sys.argv[1]))
outp = sys.argv[2]
q, ch = float(d["q"]), int(d["chunk"])
L, R, Rm, mb = int(d["L"]), int(d["R"]), int(d["Rm"]), int(d["mband"])
types, base, st = d["types"], int(d["seed_base"]), int(d["seed_step_type"])
K, eng = int(d["threads"]), d["engine"]
assert eng == "code_r2" and len(types) == 7 == len(set(types)) and ch >= 1 and K >= 1, (eng, types, ch, K)
assert R == 3 * L // 2 - 1 and Rm == R and mb == R + 1, (L, R, Rm, mb)
mem = {t: int(d["memory_max_gb"][t]) for t in types}
assert all(1 <= v <= 2650 for v in mem.values()), mem
nch = {}
for t in types:
    nm = int(d["n_max"][t])
    assert nm >= ch and nm % ch == 0, (t, nm, ch)
    nch[t] = nm // ch
    assert nch[t] <= st, ("seed ranges", t, nch[t], st)
order = sorted((Fraction(c, nch[t]), it, c) for it, t in enumerate(types) for c in range(nch[t]))
nb, bx = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 5 else (None, None)
assert nb is None or 0 <= bx < nb, (nb, bx)
drv = f"thr_driver.py . {K}" if K > 1 else "cert_driver.py"
seeds, n_lines, n_box = set(), 0, 0
with open(outp, "w") as f, open(sys.argv[5] if nb else os.devnull, "w") as g:
    for j, (key, it, c) in enumerate(order):
        t = types[it]
        seed = base + st * it + c
        assert seed not in seeds, ("seed repeats", seed)
        seeds.add(seed)
        out = f"res_c104/c104_{t}_c{c:05d}.jsonl"
        line = f"{mem[t]} {ch} {out} {drv} {q} {L} {R} {Rm} {mb} {ch} {seed} {out} - {t} 0 {eng}\n"
        f.write(line)
        n_lines += 1
        if nb and j % nb == bx:
            g.write(line)
            n_box += 1
print(n_lines, "chunks (" + "; ".join(f"{t} 0-{nch[t] - 1}" for t in types) + f"), L {L} R {R}, K {K}"
      + (f"; box {bx} of {nb}: {n_box} chunks" if nb else ""))
