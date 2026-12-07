"""developer 2 D1 certificate analysis.
usage: python an_cert.py PREREG.json OUT1.jsonl [OUT2.jsonl ...]
Reads every chunk line (lines that fail to parse are reported and ignored); a chunk index appearing more than once
must have identical records apart from wall/host/pid (asserted).  Requires every chunk j = 0 .. N/batch - 1 to be
present.  Per type: k = bad count, n = N, exact one-sided Clopper-Pearson upper bound at alpha_total / ntypes
(scipy.stats.beta.ppf(1 - a, k + 1, n - k)).  Verdict ACCEPT iff all chunks are present and every bound <= eps*."""
import sys, json
from scipy.stats import beta

cfg = json.load(open(sys.argv[1]))
N, b = int(cfg["N"]), int(cfg["batch"])
types = ["%d:%d" % (bt, bx) for bt in range(5) for bx in range(5)]
alpha = float(cfg["alpha_total"]) / len(types)
eps = float(cfg["eps_star"])
recs = {}
badlines = 0
for fn in sys.argv[2:]:
    for line in open(fn):
        try:
            r = json.loads(line)
        except Exception:
            badlines += 1
            continue
        key = r["j"]
        core = json.dumps(dict(sims=r["sims"], counts=r["counts"], bad=sorted(r["bad"])), sort_keys=True)
        if key in recs:
            assert recs[key] == core, "duplicate chunk %d disagrees" % key
        recs[key] = core
missing = [j for j in range(N // b) if j not in recs]
k = {t: 0 for t in types}
lng = {t: 0 for t in types}
for j, core in recs.items():
    c = json.loads(core)["counts"]
    for t in types:
        k[t] += c[t][2]
        lng[t] += c[t][1]
print("chunks %d/%d present, unparsable lines %d, missing %d" % (len(recs), N // b, badlines, len(missing)))
print("type      n        bad  long   UCB(alpha/%d)  eps*     verdict" % len(types))
ok = not missing
for t in types:
    u = beta.ppf(1 - alpha, k[t] + 1, N - k[t])
    v = u <= eps
    ok = ok and v
    print("%-6s %9d %6d %5d   %.4e    %.2e  %s" % (t, N, k[t], lng[t], u, eps, "PASS" if v else "FAIL"))
print("CERTIFICATE:", "ACCEPTED" if ok else ("INCOMPLETE" if missing else "REJECTED"))
