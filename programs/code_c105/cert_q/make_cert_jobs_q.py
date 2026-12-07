"""Certificate job list of a q-general registration (the q = .103 kit; REG Sec. 4, 6 as at q = .102): one line per chunk in the scheduler's
format (cert_q/sched_q.py),
   MEM_GB NSAMP OUT cert_driver.py q L R Rm mband NSAMP SEED OUT - btype FULL ENG
seed = seed_base + 1000000 * type_index + chunk (types in the registration's order), chunks 0 .. n_per_type/chunk - 1;
FULL = 1 iff chunk % full_record_every == 0 (the pre-registered full-record subset); ENG = the engine frozen in
ENGINE_SELECTED.json (one of the registration's engines; engines never mix); MEM_GB = its memory_max_gb_by_type[type]
(REDACTED_NAME's per-type rule: ceil(1.25 x the type's peak measured at the driver gate); the scheduler keeps the sum of MemoryMax
<= 2,650 GB per box); outputs res_q103/cert_<type>_c<chunk>.jsonl.
usage: make_cert_jobs_q.py prereg.json ENGINE_SELECTED.json out.txt"""
import sys, json, hashlib
reg = json.load(open(sys.argv[1])); es = json.load(open(sys.argv[2]))
types, n, ch, base = reg["types"], int(reg["n_per_type"]), int(reg["chunk"]), int(reg["seed_base"])
q, L, R, Rm, mb = reg["q"], int(reg["L"]), int(reg["R"]), int(reg["Rm"]), int(reg["mband"])
mem_t, every, eng = {t: int(v) for t, v in es["memory_max_gb_by_type"].items()}, int(reg["full_record_every"]), es["engine"]
K = -(-(R + 1) // L)
assert n % ch == 0 and n // ch <= 1000000 and Rm == R and mb == R + 1 and L <= R <= 2 * L - 1 and K == 2
assert types == ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"], types
assert reg["driver"] == "cert_driver.py", reg["driver"]
assert eng in reg["engines"], f"engine {eng} is not registered"
assert sorted(mem_t) == sorted(types) and all(1 <= v <= 2650 for v in mem_t.values()), mem_t
assert es["registration_sha256"] == hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest(), "ENGINE_SELECTED is for another registration"
with open(sys.argv[3], "w") as f:
    for ti, bt in enumerate(types):
        for c in range(n // ch):
            seed = base + 1000000 * ti + c
            out = f"res_q103/cert_{bt}_c{c:04d}.jsonl"
            f.write(f"{mem_t[bt]} {ch} {out} cert_driver.py {q} {L} {R} {Rm} {mb} {ch} {seed} {out} - {bt} {int(c % every == 0)} {eng}\n")
print(len(types) * (n // ch), "chunks, engine", eng)
