"""C-LOOKTEST of the q = .104 certificate (REG_q104 Sec. 5 and 8: the pinned look program's TEST at the registered sizes
and c_j, after the fill and compare; the look logic cases of REG_q103 v6 Sec. 5): the snapshot's look program
c104_q/look_c104.py on fake records at the registered design, its decisions checked against the decisions each case is
built to give AND against an independent recomputation by the snapshot's analysis program c104_q/an_cert_c104.py
(--kit-log: every kit decision reproduced).
The design is read from Command 2'''s output (its "selected:" line, with the fill's regex; the looks and c_j as printed)
into OUTDIR/design_LOOKTEST.json: the seven types, q = .104, (L, R = 1.5L - 1), chunks of 40, n_max and looks per row,
eps*_t and the alphas of REG Sec. 1 and 4, seed_step_type 10^6, a TEST seed base (fake records only), and the look and
analysis programs' sha256 from SNAP.  Case 0 is the analysis program's own design self-check (kmax and unions at these
sizes, no record).  Then, each in OUTDIR/<case>/ (chunk files c104_<type>_c<chunk:05d>.jsonl of 40 fake records each;
bad = flag true; the stall line as the scheduler writes it):
  acc1    bulk accepted at look 1 with exactly c_1 bad
  acc2    bulk c_1 + 1 bad by look 1 (continue), c_2 by look 2: accepted at look 2
  acc3    bulk continue, continue, then exactly c_3 by look 3: accepted at look 3
  fut3    bulk c_3 + 1 by look 3, the last bad sample in the look's last chunk: fail at look 3
  futF    bulk: the bad count passes c_3 inside the first look's prefix: fail F<m> at the first such prefix
  edges   L0 accepted at look 1 (0 bad), L1 continue then accepted at look 2, L2 futility F<m>; the kit then decides
          nothing more (R0..R2 have records but no decision)
  stall   a stall line in R0's last chunk before its look 1: continue
  short   bulk accepted at look 1 while R1 is 26 chunks short of its look 1 (no decision for R1)
  alert1  a complete R2 chunk with a wrong seed: LOOK_ALERT (exit 7; the next pass exits 0, the cached chunk still
          ending R2's prefix), no decision for R2
  alert2  two complete copies of an L0 chunk that differ: LOOK_ALERT (exit 7 at every pass), no decision for L0
Writes OUTDIR/LOOKTEST_SUMMARY.tsv for the verdict (kit/verdict_c104.py C-LOOKTEST): "#look<TAB>sha256=<...>",
"#sizes<TAB>bulk=<n1>,<n2>,<n3>:<c1>,<c2>,<c3> edge=<...>" (n_j in samples), then "case<TAB>ok|FAIL" per case.  OUTDIR must
not exist.  Run on the host00 under the light rule (one core, own scope, guard).
usage: test_look_c104.py SNAP CMD2_OUT OUTDIR"""
import sys, os, re, json, hashlib, subprocess

SNAP, CMD2, OUT = os.path.abspath(sys.argv[1]), sys.argv[2], os.path.abspath(sys.argv[3])
assert not os.path.exists(OUT), f"{OUT} exists"
LOOK, AN = f"{SNAP}/c104_q/look_c104.py", f"{SNAP}/c104_q/an_cert_c104.py"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
T = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
EPS = {"bulk": 3.29e-4, **{t: 9.87e-4 for t in T[1:]}}


def nums(s):
    return [int(x) for x in re.findall(r"\d+", s)]


sel = [l.strip() for l in open(CMD2) if l.strip().startswith("selected:")]
assert len(sel) == 1, "no single 'selected:' line"
m = re.fullmatch(r"selected: L (\d+), bulk n (\d+) \(n_max (\d+), looks ([\[\(][\d, ]+[\]\)]), c ([\[\(][\d, ]+[\]\)])\), "
                 r"edge n (\d+) \(n_max (\d+), looks ([\[\(][\d, ]+[\]\)]), c ([\[\(][\d, ]+[\]\)])\); risk ([\d.]+); "
                 r"[internal cost accounting omitted]", sel[0])
assert m, "the 'selected:' line does not have Command 2'''s form"
L = int(m[1]); R = 3 * L // 2 - 1
row = {"bulk": (int(m[3]), nums(m[4]), nums(m[5])), "edge": (int(m[7]), nums(m[8]), nums(m[9]))}
for k, (nm, lk, cc) in row.items():
    assert len(lk) == 3 == len(cc) and lk[-1] == nm and all(x % 40 == 0 for x in lk), (k, row[k])
rw = lambda t: row["bulk" if t == "bulk" else "edge"]
d = {"name": "LOOKTEST-NOT-A-REGISTRATION", "q": 0.104, "L": L, "R": R, "Rm": R, "mband": R + 1, "types": T, "chunk": 40,
     "n_max": {t: rw(t)[0] for t in T},
     "looks": {t: [{"j": j + 1, "n": rw(t)[1][j], "chunks": rw(t)[1][j] // 40, "c": rw(t)[2][j]} for j in range(3)] for t in T},
     "eps_star": EPS, "alpha_type": 1e-9, "alpha_look": 1e-9 / 3, "seed_base": 9798800000, "seed_step_type": 1000000,
     "test_thresholds": False, "command2": {"file": os.path.abspath(CMD2), "sha256": sha(CMD2), "selected_line": sel[0]},
     "programs": {"look": {"file": "c104_q/look_c104.py", "sha256": sha(LOOK)},
                  "analysis": {"file": "c104_q/an_cert_c104.py", "sha256": sha(AN)}}}
os.makedirs(OUT)
DJ = f"{OUT}/design_LOOKTEST.json"
json.dump(d, open(DJ, "x"), indent=1)
M = {t: [x["chunks"] for x in d["looks"][t]] for t in T}
Cc = {t: [x["c"] for x in d["looks"][t]] for t in T}
base, step = d["seed_base"], d["seed_step_type"]


def line(t, c, s, bad=False, stall=False, seed=None):
    sd = base + step * T.index(t) + c if seed is None else seed
    if stall:
        return f'{{"q": 0.104, "L": {L}, "R": {R}, "type": "{t}", "seed": {sd}, "s": {s}, "stalled": true, "flag": true}}'
    return (f'{{"q": 0.104, "L": {L}, "R": {R}, "Rm": {R}, "mband": {R + 1}, "type": "{t}", "seed": {sd}, "s": {s}, '
            f'"eng": "fake", "flag": {"true" if bad else "false"}, "long": false}}')


def spread(k, lo, hi):
    """k bad samples at distinct (chunk, s) in chunks lo .. hi - 1, spread out"""
    return [(lo + (i * (hi - lo)) // max(k, 1), i % 40) for i in range(k)]


def write(case, nch, bad=(), stall=(), wrong_seed=(), copy=()):
    """nch: {type: chunks}; bad / stall / wrong_seed: {(type, chunk, s)}; copy: [(type, chunk, s)] a differing copy in boxB/"""
    dd = f"{OUT}/{case}"
    os.makedirs(dd)
    bad, stall, ws = set(bad), set(stall), set(wrong_seed)
    for t, n in nch.items():
        for c in range(n):
            ls = [line(t, c, s, (t, c, s) in bad, (t, c, s) in stall, base + step * T.index(t) + c + 7 if (t, c, s) in ws else None)
                  for s in range(40)]
            with open(f"{dd}/c104_{t}_c{c:05d}.jsonl", "w") as f:
                f.write("\n".join(ls) + "\n")
    for t, c, s in copy:
        os.makedirs(f"{dd}/boxB", exist_ok=True)
        ls = [line(t, c, x, x == s) for x in range(40)]
        with open(f"{dd}/boxB/c104_{t}_c{c:05d}.jsonl", "w") as f:
            f.write("\n".join(ls) + "\n")
    return dd


def run(args):
    p = subprocess.run([sys.executable, "-I", "-B"] + args, capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


res = []


def case(name, nch, want, look_rc=0, look_rc2=None, an_rc=None, **kw):
    dd = write(name, nch, **kw)
    st = f"{dd}.looks"
    rl, ol = run([LOOK, DJ, dd, st])
    rl2, ol2 = run([LOOK, DJ, dd, st])                  # a second pass decides nothing new
    lg = f"{st}/decisions.log"
    got = [" ".join(l.split()[1:]) for l in open(lg)] if os.path.exists(lg) else []
    ra, oa = run([AN, DJ, dd, "--kit-log", lg]) if got else (None, "")
    ok = (rl == look_rc and rl2 == (look_rc if look_rc2 is None else look_rc2) and got == want
          and (not got or "every decision reproduced" in oa) and (an_rc is None or ra == an_rc)
          and (look_rc != 7 or os.path.exists(f"{st}/LOOK_ALERT")))
    res.append((name, ok))
    print(f"{'ok  ' if ok else 'FAIL'} {name}: look rc {rl}/{rl2}, decisions {got}" + (f", analysis rc {ra}" if got else "")
          + ("" if ok else f"; want {want} rc {look_rc}/{an_rc}; look: {ol[-300:]} analysis: {oa[-400:]}"), flush=True)


mb, cb = M["bulk"], Cc["bulk"]
me, ce = M["L0"], Cc["L0"]
rc0, o0 = run([AN, DJ, f"{OUT}/none"])
ok0 = rc0 == 6 and "VERIFICATION FAILURE" not in o0 and o0.count("(<= alpha_type 1e-09: yes)") == 7
res.append(("design", ok0))
print(f"{'ok  ' if ok0 else 'FAIL'} design: the analysis program's own kmax and unions at these sizes (rc {rc0})", flush=True)
case("acc1", {"bulk": mb[0]}, ["bulk 1 accept"], an_rc=6, bad=[("bulk", c, s) for c, s in spread(cb[0], 0, mb[0])])
b1 = spread(cb[0] + 1, 0, mb[0])
case("acc2", {"bulk": mb[1]}, ["bulk 1 continue", "bulk 2 accept"], an_rc=6,
     bad=[("bulk", c, s) for c, s in b1 + spread(cb[1] - cb[0] - 1, mb[0], mb[1])])
b2 = b1 + spread(cb[1] - cb[0], mb[0], mb[1])
case("acc3", {"bulk": mb[2]}, ["bulk 1 continue", "bulk 2 continue", "bulk 3 accept"], an_rc=6,
     bad=[("bulk", c, s) for c, s in b2 + spread(cb[2] - cb[1] - 1, mb[1], mb[2])])
case("fut3", {"bulk": mb[2]}, ["bulk 1 continue", "bulk 2 continue", "bulk 3 fail"], an_rc=4,
     bad=[("bulk", c, s) for c, s in b2 + spread(cb[2] - cb[1] - 1, mb[1], mb[2] - 1) + [(mb[2] - 1, 39)]])
nf = cb[2] // 4 + 1                                    # 4 bad per chunk: the count first passes c_3 in chunk nf - 1
case("futF", {"bulk": nf + 5}, [f"bulk F{nf} fail"], an_rc=4, bad=[("bulk", c, s) for c in range(nf) for s in range(4)])
nf2 = ce[2] // 4 + 1
case("edges", {"L0": me[0], "L1": me[1], "L2": nf2 + 3, "R0": me[0], "R1": me[0], "R2": me[0]},
     ["L0 1 accept", "L1 1 continue", "L1 2 accept", f"L2 F{nf2} fail"], an_rc=4,
     bad=[("L1", c, s) for c, s in spread(ce[0] + 1, 0, me[0]) + spread(ce[1] - ce[0] - 1, me[0], me[1])]
     + [("L2", c, s) for c in range(nf2) for s in range(4)])
case("stall", {"R0": me[0]}, ["R0 1 continue"], an_rc=6, stall=[("R0", me[0] - 1, 39)])
case("short", {"bulk": mb[0], "R1": me[0] - 26}, ["bulk 1 accept"], an_rc=6)
case("alert1", {"R2": me[0]}, [], look_rc=7, look_rc2=0, wrong_seed=[("R2", 5, 0)])   # later passes: the cached chunk ends the prefix
case("alert2", {"L0": me[0]}, [], look_rc=7, copy=[("L0", 3, 0)])                    # the copies are compared at every pass
lk = lambda t: ",".join(str(x["n"]) for x in d["looks"][t]) + ":" + ",".join(str(x["c"]) for x in d["looks"][t])
with open(f"{OUT}/LOOKTEST_SUMMARY.tsv", "x") as f:
    f.write(f"#look\tsha256={sha(LOOK)}\n#sizes\tbulk={lk('bulk')} edge={lk('L0')}\n" + "".join(f"{n}\t{'ok' if o else 'FAIL'}\n" for n, o in res))
print(f"LOOKTEST L {L}: bulk={lk('bulk')} edge={lk('L0')}: {sum(o for _, o in res)}/{len(res)} cases ok; summary {OUT}/LOOKTEST_SUMMARY.tsv")
sys.exit(0 if all(o for _, o in res) else 1)
