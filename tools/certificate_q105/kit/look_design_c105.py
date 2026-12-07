#!/usr/bin/env python3
"""The C-LOOKTEST design (REG_q105 Sec. 8 row 17; REDACTED_NAME desk, written by successor REDACTED_NAME): a frames design JSON, NOT a
registration, from rule v7's decision output, for kit/looktest_c105.py after the fill and before the FINAL exists.
The binding DECISION line and its level line give L, R, n, the looks and c_j, checked as kit/gen_c105_final_v4.py checks
them against REG Sec. 4 (n_max = 160 ceil(1.25 n / 160); looks n_max x 1/2, 3/4, 1 in whole chunks of 40; c_j = kmax at the
level set's eps*; union <= 1e-9). Seeds and MemoryMax are placeholders (seed_base 1, 1 GiB): the look program reads
neither; make_c105_jobs.py needs them.
usage: look_design_c105.py DECIDE_OUT OUT_JSON      (OUT_JSON is created, never overwritten)"""
import json, math, re, sys
from decimal import Decimal
from fractions import Fraction
from scipy.stats import binom

TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
LEVELS = {"M3c": ("3.62e-4", "4.8"), "M3c-off": ("3.54e-4", "4.5")}
CH, A_LOOK, A_TYPE = 40, 1e-9 / 3, 1e-9


def kmax(n, eps, alpha):
    la, k = math.log(alpha), -1
    while k + 1 <= n and binom.logcdf(k + 1, n, eps) <= la:
        k += 1
    return k


lines = [l.rstrip("\n") for l in open(sys.argv[1])]
nb = [l for l in lines if l.strip()]
m = re.fullmatch(r"DECISION: L = (\d+), bulk n = (\d+), edge n = (\d+), risk [0-9.]+, worst case \$[0-9,]+, total "
                 r"\$[0-9,]+ <= \$14,000 \(levels (M3c|M3c-off)\)", nb[-1])
assert m, ("not a binding DECISION line", nb[-1])
L, n_b, n_e, lv = int(m[1]), int(m[2]), int(m[3]), m[4]
lvl = [l for l in lines if l.startswith(f"  {lv}: L ")]
assert len(lvl) == 1
m2 = re.match(rf"  {re.escape(lv)}: L (\d+) \(R (\d+)\), bulk n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\), "
              rf"edge n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\); ", lvl[0])
assert m2 and (int(m2[1]), int(m2[3]), int(m2[6])) == (L, n_b, n_e)
R = int(m2[2])
assert 2 * R == 3 * L - 2
eb, kap = (Decimal(x) for x in LEVELS[lv])
eps = dict({"bulk": float(eb)}, **{t: float(kap * eb) for t in TYPES[1:]})
looks, n_max = {}, {}
for t0, n, lk, cs in (("bulk", n_b, m2[4], m2[5]), ("L0", n_e, m2[7], m2[8])):
    nm = 160 * math.ceil(Fraction(5 * n, 4) / 160)
    want = [nm // 2, 3 * nm // 4, nm]
    assert [int(x) for x in lk.split(",")] == want and all(x % CH == 0 for x in want), (t0, "looks")
    c = [kmax(x, eps[t0], A_LOOK) for x in want]
    assert [int(x) for x in cs.split(",")] == c, (t0, "c_j")
    assert sum(float(binom.cdf(a, x, eps[t0])) for a, x in zip(c, want)) <= A_TYPE
    for t in (["bulk"] if t0 == "bulk" else TYPES[1:]):
        n_max[t] = nm
        looks[t] = [{"j": j + 1, "n": x, "chunks": x // CH, "c": a} for j, (x, a) in enumerate(zip(want, c))]
d = {"name": "C-LOOKTEST design (not a registration)", "kind": "frames", "q": 0.105, "L": L, "R": R, "Rm": R, "mband": R + 1,
     "types": TYPES, "chunk": CH, "frames": {"bulk": n_max["bulk"] // CH, "L": n_max["L0"] // CH, "R": n_max["L0"] // CH},
     "n": dict({"bulk": n_b}, **{t: n_e for t in TYPES[1:]}), "n_max": n_max, "looks": looks, "eps_star": eps,
     "levels": lv, "alpha_type": A_TYPE, "alpha_look": A_LOOK, "threads": 3, "engine": "code_r2", "file_prefix": "c105",
     "seed_base": 1, "seed_step_type": 1_000_000, "cap_gb": 2600, "memory_max_gb": {"bulk": 1, "L": 1, "R": 1},
     "decision_line": nb[-1]}
with open(sys.argv[2], "x") as f:
    json.dump(d, f, indent=1)
print(f"C-LOOKTEST design: L {L} R {R} levels {lv}; frames {d['frames']}; {sys.argv[2]}")
