"""developer 2 D1: extra structural checks on certificate output records (reviewer report 12l suggestion; NOT part of the
frozen acceptance rule, which is src/an_cert.py).  Reads no per-type results beyond what the asserts need.
usage: python check_records.py PREREG.json NB OUT1.jsonl [OUT2.jsonl ...]
Checks, for every parsable record: sims == [16 j, 16 j + 16) (batch from the prereg); exactly the 25 types
"bt:bx" (bt, bx in 0..4) with integer triples [flag, long, bad], bad == (flag or long) summed consistently
(bad <= flag + long, bad >= max(flag, long)); every bad-list entry lies inside the chunk's simulation range and names
a type whose count is positive; the record's shard j % NB equals the file's shard (from its name out_shard<B>);
duplicate chunks are identical.  Prints one summary line and exits 1 on any violation."""
import sys, os, re, json

cfg = json.load(open(sys.argv[1]))
NB = int(sys.argv[2])
b = int(cfg["batch"])
types = {"%d:%d" % (i, k) for i in range(5) for k in range(5)}
seen = {}
bad = 0
nrec = 0
for fn in sys.argv[3:]:
    m = re.search(r"out_shard(\d+)\.jsonl$", os.path.basename(fn))
    shard = int(m.group(1)) if m else None
    for line in open(fn):
        try:
            r = json.loads(line)
        except Exception:
            continue
        nrec += 1
        j = r["j"]
        ok = r["sims"] == [b * j, b * j + b] and set(r["counts"]) == types
        if shard is not None and j % NB != shard:
            ok = False
        for t, c in r["counts"].items():
            if not (isinstance(c, list) and len(c) == 3 and all(isinstance(x, int) and x >= 0 for x in c)):
                ok = False
                break
            f, lg, bd = c
            if not (max(f, lg) <= bd <= f + lg):
                ok = False
        nb_by_type = {}
        for s, t, f, lg in r["bad"]:
            if not (b * j <= s < b * j + b) or t not in types or not (f or lg):
                ok = False
            nb_by_type[t] = nb_by_type.get(t, 0) + 1
        for t, c in r["counts"].items():
            if nb_by_type.get(t, 0) != c[2]:
                ok = False
        core = json.dumps(dict(sims=r["sims"], counts=r["counts"], bad=sorted(r["bad"])), sort_keys=True)
        if j in seen and seen[j] != core:
            ok = False
        seen[j] = core
        if not ok:
            bad += 1
print(json.dumps(dict(records=nrec, distinct_chunks=len(seen), violations=bad,
                      verdict="PASS" if bad == 0 else "FAIL")))
sys.exit(1 if bad else 0)
