"""Check of the driver gate (cert_q/drv_gate_q.sh): reads DIR/cd_<type>.jsonl (and, under code_r2, DIR/p2_<type>.jsonl),
DIR/rsA.jsonl and DIR/rsB.jsonl and writes DIR/DRV_GATE.txt with one line
  drv gate q=Q L=.. R=.. engine ENG: equivalence a/b, resume c/2, peak maxrss P MB -> memory_max_gb M, NW N;
  per type bulk:P_t/M_t/N_t L0:... R2:...: PASS|FAIL
PASS iff: every cd file holds samples 0, 1, 2 of its type with FULL = 1, this engine and the registered q, L, R; under
code_r2 every sample's c0sha (post3r2/rec_main: the first 16 hex digits of the same sha256), flag/long/nres/reach and
rmax_w equal post3r2's; records 1 and 2 of rsA and rsB equal on every lean field but t_pw / maxrss_mb.
Memory (REDACTED_NAME's per-type rule for the q = .103 kit, 31 Oct): P_t = the largest maxrss_mb of type t's cert_driver records
(bulk also over rsA / rsB), M_t = ceil(1.25 P_t / 1024) GiB, N_t = min(192, floor(2650 / M_t)); P, M, N = the largest
P_t, M_t and the smallest N_t (the binding type, as a single cap would be).
usage: drv_check_q.py DIR Q L R ENG"""
import sys, os, json, math
d, Q, L, R, eng = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
types = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
skip = {"t_pw", "maxrss_mb"}


def load(p):
    if not os.path.exists(p):
        return []
    with open(p) as f:
        return [json.loads(l) for l in f if l.strip()]


ok, notes, peak_t, neq, ntot = True, [], {}, 0, 0
for ti, t in enumerate(types):
    cd = load(f"{d}/cd_{t}.jsonl")
    good = ([r["s"] for r in cd] == [0, 1, 2] and all(r["eng"] == eng and r.get("full") is True and r["type"] == t and
            abs(r["q"] - Q) < 1e-12 and r["L"] == L and r["R"] == R and r["seed"] == 9480000000 + 1000 * ti for r in cd))
    if not good:
        ok = False; notes.append(f"cd_{t}: {len(cd)} records, incomplete or inconsistent")
    peak_t[t] = max([0] + [r["maxrss_mb"] for r in cd])
    if eng == "code_r2":
        p2 = {(r["seed"], r["s"]): r for r in load(f"{d}/p2_{t}.jsonl")}
        for x in cd:
            ntot += 1
            y = p2.get((x["seed"], x["s"]))
            same = (y is not None and y["btype"] == t and y["c0sha"] == x["c0sha"][:16] and
                    all(y["pw"][k] == x[k] for k in ("flag", "long", "nres", "reach")) and
                    [float(v) for v in y["rmax_w"]] == x["rmax_w"])
            neq += same
            if not same:
                ok = False; notes.append(f"equivalence {t} s={x['s']}: differs")
        if ntot != 3 * (ti + 1):
            ok = False
rsA, rsB = load(f"{d}/rsA.jsonl"), load(f"{d}/rsB.jsonl")
nrs = sum(1 for s in (1, 2) if len(rsA) > s and len(rsB) > s and
          {k: v for k, v in rsA[s].items() if k not in skip} == {k: v for k, v in rsB[s].items() if k not in skip})
if not (len(rsA) == 3 and len(rsB) == 3 and nrs == 2 and all(r["eng"] == eng for r in rsA + rsB)):
    ok = False; notes.append(f"resume: rsA {len(rsA)}, rsB {len(rsB)} records, {nrs}/2 equal")
peak_t["bulk"] = max([peak_t["bulk"]] + [r["maxrss_mb"] for r in rsA + rsB])
mm_t = {t: max(1, math.ceil(1.25 * peak_t[t] / 1024)) for t in types}
nw_t = {t: min(192, 2650 // mm_t[t]) for t in types}
peak, mem, nw = max(peak_t.values()), max(mm_t.values()), min(nw_t.values())
per = " ".join(f"{t}:{peak_t[t]}/{mm_t[t]}/{nw_t[t]}" for t in types)
line = (f"drv gate q={Q:g} L={L} R={R} engine {eng}: equivalence {neq}/{ntot if eng == 'code_r2' else 'n/a'}, resume {nrs}/2, "
        f"peak maxrss {peak} MB -> memory_max_gb {mem}, NW {nw}; per type {per}: {'PASS' if ok else 'FAIL'}")
with open(f"{d}/DRV_GATE.txt", "w") as f:
    f.write("".join(n + "\n" for n in notes) + line + "\n")
print(*notes, line, sep="\n")
sys.exit(0 if ok else 3)
