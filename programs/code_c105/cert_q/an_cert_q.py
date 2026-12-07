"""q = .102 certificate analysis on the LEAN records (REG_q102_D6_v1 Sec. 7; template Sec. 6).  The job list must be
exactly the registration's (every (type, chunk) once, seed = seed_base + 1000000 * type_index + chunk, one registered
engine for all jobs); every registered chunk must be present and complete (exactly `chunk` records with s = 0 .. chunk - 1
in order, each with the registered q, L, R, Rm, mband, type, chunk seed and engine; full B1-style fields exactly in the
full-record subset); no seed twice; n_per_type records per type (asserted); bad = flag or long; per type the exact
one-sided Clopper-Pearson upper bound at alpha_total / #types; ACCEPT iff no problem and every bound <= eps_star
(equivalently k_t <= k_accept for every type).  Lists the bad samples (type, seed, s) for the replays (Sec. 7).
usage: an_cert_q.py prereg.json jobs.txt resdir"""
import sys, json, os, glob
from scipy.stats import beta
reg = json.load(open(sys.argv[1])); jobs = [l.split() for l in open(sys.argv[2]) if l.strip()]; resdir = sys.argv[3]
types, a, eps = reg["types"], reg["alpha_total"] / len(reg["types"]), reg["eps_star"]
base, nch = int(reg["seed_base"]), int(reg["n_per_type"]) // int(reg["chunk"])
count = {t: [0, 0] for t in types}
problems, seen, keys, engs, bad = 0, set(), set(), set(), []
for job in jobs:
    mem, nsj, out, drv, q, L, R, Rm, mb, ns, seed, out2, dl, bt, full, eng = job
    c = int(os.path.basename(out).rsplit("_c", 1)[1].split(".")[0])
    assert out == out2 and drv == "cert_driver.py" and nsj == ns and int(ns) == int(reg["chunk"]), job
    assert bt in types and 0 <= c < nch and int(seed) == base + 1000000 * types.index(bt) + c, f"job not in the seed rule: {job}"
    assert (bt, c) not in keys and full == str(int(c % int(reg["full_record_every"]) == 0)), job
    keys.add((bt, c)); engs.add(eng)
    p = os.path.join(resdir, os.path.basename(out))
    if not os.path.exists(p):
        problems += 1; print("MISSING", p); continue
    try:
        recs = [json.loads(l) for l in open(p)]
    except json.JSONDecodeError:
        problems += 1; print("UNPARSABLE", p); continue
    ok = (len(recs) == int(ns) and [r["s"] for r in recs] == list(range(int(ns))) and
          all(r["seed"] == int(seed) and r["type"] == bt and r["L"] == int(L) and r["R"] == int(R) and r["Rm"] == int(Rm)
              and r["mband"] == int(mb) and abs(r["q"] - float(q)) < 1e-12 and len(r["c0sha"]) == 64 and r["eng"] == eng
              and bool(r.get("full", False)) == (full == "1") for r in recs))
    if not ok:
        problems += 1; print("INCOMPLETE/INCONSISTENT", p, len(recs)); continue
    if int(seed) in seen:
        problems += 1; print("DUPLICATE SEED", seed); continue
    seen.add(int(seed))
    count[bt][0] += len(recs)
    for r in recs:
        if r["flag"] or r["long"]:
            count[bt][1] += 1; bad.append((bt, int(seed), r["s"], os.path.basename(p)))
assert len(keys) == len(types) * nch, f"job list has {len(keys)} of {len(types) * nch} registered chunks"
assert len(engs) == 1 and engs <= set(reg["engines"]), f"engines {engs}"
for t, (N, k) in count.items():
    if N != reg["n_per_type"]:
        problems += 1; print(f"TYPE {t}: N = {N} != n_per_type = {reg['n_per_type']}")
accept = problems == 0
for t, (N, k) in count.items():
    ub = 1.0 if N == 0 else (1.0 if k >= N else float(beta.ppf(1 - a, k + 1, N - k)))
    accept &= ub <= eps and k <= reg["k_accept"]
    print(f"type {t}: N={N} bad={k} CP upper (alpha {a:.4g}) = {ub:.6g}  {'<=' if ub <= eps else '>'} {eps}")
for b in bad:
    print("BAD (replay)", *b)
rr = os.path.join(resdir, "run_records")
wd = sum(1 for p in glob.glob(os.path.join(rr, "*", "watchdog.log")) for l in open(p) if l.strip())
fa = sum(1 for p in glob.glob(os.path.join(rr, "*", "attempts", "*.txt")) for l in open(p) if l.strip())
st = len(glob.glob(os.path.join(rr, "*", "STALLED_*")))
print(f"run records ({rr}; not part of the acceptance): {wd} watchdog stops, {fa} failed attempts, {st} stalled chunks")
print("engine:", *engs, " problems:", problems, " ACCEPT" if accept else " NOT ACCEPTED")
