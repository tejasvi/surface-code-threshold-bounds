"""Seed draw of the q = .104 certificate (REDACTED_NAME's REG_q104 Sec. 4, the REG_q103 method; step 2 of Sec. 9, before the
fill): seed_base = secrets.randbits(52) x 1000 + 7 from OS entropy, redrawn until the block [seed_base, seed_base +
7 x 10^6) (seed = seed_base + 10^6 x i_t + chunk, i_t = 0..6) is disjoint from every range of REDACTED_NAME's seed list
m103/an/mseed_20261108T141719Z/seed_list_m103.tsv (REDACTED_SHA, 50 ranges), from the margin study's arms
[9,810,600,000, 9,812,807,499] and from every range in EXTRA (TSV "first<TAB>last<TAB>source"; the ranges added before
the freeze).  Every draw is recorded in OUT (JSON, must not exist): {"seed_base": the last draw, "draws": [{"utc",
"seed_base", "block", "clashes"}...], "rule", "seed_list": {file, sha256}, "extra": {file, sha256} or null}.  Prints the
drawn base and the number of draws.  C-SEED then audits the block by REDACTED_NAME's method (a clash found there: a new draw
here, recorded in a new record, then C-SEED again).
usage: draw_seed_c104.py OUT [EXTRA]"""
import sys, os, json, secrets, hashlib, datetime

SEED_LIST = ("REDACTED_PATH/m103/an/mseed_20261108T141719Z/seed_list_m103.tsv",
             "REDACTED_SHA256")
MARGIN_ARMS = (9810600000, 9812807499, "the margin study's arms (MARGIN_q103_design_v6 Sec. B)")
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
out = sys.argv[1]
assert not os.path.exists(out), f"{out} exists"
assert sha(SEED_LIST[0]) == SEED_LIST[1], "seed list differs from its pin"


def ranges(p):
    return [(int(a), int(b), s) for a, b, s in (l.rstrip("\n").split("\t", 2) for l in open(p) if l.strip() and not l.startswith("#"))]


used = ranges(SEED_LIST[0])
assert len(used) == 50, len(used)
extra = ranges(sys.argv[2]) if len(sys.argv) > 2 else []
used += extra + [MARGIN_ARMS]
draws = []
while True:
    base = secrets.randbits(52) * 1000 + 7
    blk = (base, base + 7 * 10 ** 6 - 1)
    clash = [s for a, b, s in used if not (b < blk[0] or a > blk[1])]
    draws.append({"utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ"), "seed_base": base,
                  "block": list(blk), "clashes": clash})
    if not clash:
        break
    assert len(draws) < 100, "100 draws without a free block"
rec = {"seed_base": base, "draws": draws,
       "rule": "REG_q104 Sec. 4: secrets.randbits(52) x 1000 + 7, redrawn until [seed_base, seed_base + 7 x 10^6) is disjoint "
               "from the seed list, the margin arms and the added ranges; seed = seed_base + 10^6 x i_t + chunk",
       "seed_list": {"file": SEED_LIST[0], "sha256": SEED_LIST[1]},
       "extra": {"file": os.path.abspath(sys.argv[2]), "sha256": sha(sys.argv[2])} if len(sys.argv) > 2 else None}
with open(out, "x") as f:
    json.dump(rec, f, indent=1)
    f.write("\n")
os.chmod(out, 0o444)
print(f"seed_base {base} after {len(draws)} draw(s); block [{blk[0]}, {blk[1]}]; record {out} ({sha(out)[:8]})")
