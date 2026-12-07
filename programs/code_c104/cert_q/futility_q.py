"""Interim futility check of the q = .102 certificate (REG_q102_D6_v1 Sec. 6), run at every pull: reads every complete
record line of the chunk files cert_<type>_c<chunk>.jsonl under the given dirs (any subset of the run; a partial last line
is ignored) and stops the run iff some type's bad count (flag or long) exceeds k_accept.  It prints only whether that
happened; the counts and bad seeds are printed only at a stop (Sec. 6: counts are reported only at the end or at a
futility stop).  Exit 0 = continue, 9 = FUTILITY STOP (all jobs stop; these seeds are never reused).
usage: futility_q.py prereg.json RESDIR..."""
import sys, json, os, glob, time
reg = json.load(open(sys.argv[1]))
kacc, types = int(reg["k_accept"]), reg["types"]
cnt = {t: [0, 0, []] for t in types}
for d in sys.argv[2:]:
    for p in sorted(glob.glob(os.path.join(d, "cert_*_c*.jsonl"))):
        with open(p, "rb") as f:
            b = f.read()
        for line in b[:b.rfind(b"\n") + 1].splitlines():
            r = json.loads(line)
            c = cnt[r["type"]]
            c[0] += 1
            if r["flag"] or r["long"]:
                c[1] += 1; c[2].append((r["seed"], r["s"]))
over = [t for t in types if cnt[t][1] > kacc]
stamp = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
if not over:
    print(f"futility check {stamp}: no type above k = {kacc} ({sum(c[0] for c in cnt.values())} records read)")
    sys.exit(0)
print(f"FUTILITY STOP {stamp}: types {over} above k = {kacc}")
for t in types:
    print(f"type {t}: N={cnt[t][0]} bad={cnt[t][1]} bad (seed, s): {cnt[t][2]}")
sys.exit(9)
