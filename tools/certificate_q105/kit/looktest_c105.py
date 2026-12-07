"""C-LOOKTEST harness (REG_q105 Sec. 8 row 17; REDACTED_NAME desk, written by successor REDACTED_NAME): the pinned look program
look_c105.py run at a FINAL's registered sizes, levels and c_j on REDACTED_NAME, against an oracle that knows only the planted counts.
Engine, per scenario: the registered list (make_c105_jobs.py on the FINAL) is dealt whole, with each line's full target
list, as master job file queue/machine00.jobs (the look reads only registered-order prefixes, so lines past a decision are
never read); chunk files are completed in list order in stages (stage 1 = every line holding a planted bad, at least bulk
c0, L c0 and R c0; every look-1 prefix must still be incomplete after it, else the scenario FAILs as "design too small",
so that S2-lite (a)'s curtailed decisions are exercised; then STAGES - 1 equal parts), with look_c105.py after each stage
until every type is decided. Records carry q, L, R, Rm, mband, frame, targets, seed, s and per_target (flag, long) as
s1drv writes them. A type's k planted bads sit at the start of its registered order (s = 0.. in its first chunks; at the
registered sizes all in c0), inside every look's prefix, so it has k_j = k at each look j.
Oracle: for j = 1, 2, 3: accept@j if k <= c_j; else continue@j while j < 3 and k <= c_3; else fail@j. Checked: each type's
logged (look, decision) sequence equals the oracle's, the first non-accept decision is "curtailed", FAIL is written iff a
type fails, and eligible.json ends with every type closed.
Scenarios (k per type from the FINAL's c_j): A every type at max(c_1, 0), plus a planted copy of bulk c0 with every record
bad in res_c105/sealed/ that must change nothing; B every type at c_1 + 1; C every type at c_2 + 1; D bulk at c_3 + 1 (the
other types at 0); E R1 at c_3 + 1 (the others at 0); F every type at c_1 + 1 planted in the LAST chunks of its look-1
prefix, so they appear only with the complete prefix: the first decision is "complete" (this catches an accept rule that
the curtailed path would hide).
--extra (the kit TEST's use, on a TEST design): for A, B, C and F also merge_c105.py over the box dir (the sealed copy must not
reach the merge) and an_cert_c105.py --kit-log on the merged set: it must accept and reproduce every logged decision.
Writes OUT/LOOKTEST_SUMMARY.txt: "#final sha256=.. look sha256=.. make sha256=.. [merge sha256=.. an_cert sha256=..]", one
"scenario<TAB>ok|FAIL<TAB>detail" line each, then "LOOKTEST <n_ok>/<n> ok L=<L> levels=<LV> n=<n_bulk>,<n_edge>
c_bulk=<c1,c2,c3> c_edge=<c1,c2,c3>". Exit 0 iff every scenario run is ok.
usage: looktest_c105.py FINAL_JSON KIT_DIR OUT_DIR [--scenario A|B|C|D|E|F] [--stages N] [--extra]
  KIT_DIR: the c105_q folder with look_c105.py and make_c105_jobs.py (and merge_c105.py, an_cert_c105.py for --extra);
  OUT_DIR must not exist and is the only folder written."""
import json, os, re, sys, glob, hashlib, subprocess

args = sys.argv[1:]
opt = {"--scenario": None, "--stages": "6"}
for o in ("--scenario", "--stages"):
    if o in args:
        i = args.index(o)
        opt[o] = args[i + 1]
        del args[i:i + 2]
extra = "--extra" in args
args = [a for a in args if a != "--extra"]
if len(args) != 3:
    print(__doc__.rsplit("usage: ", 1)[1]); sys.exit(2)
FP, KIT, OUT = (os.path.abspath(a) for a in args)
assert not os.path.exists(OUT), ("OUT_DIR exists", OUT)
os.makedirs(OUT)
PY = sys.executable
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
F = json.load(open(FP))
assert F["kind"] == "frames", "a frames FINAL"
TYPES, CH, PRE = F["types"], int(F["chunk"]), F["file_prefix"]
SIDE_OF = {"L0": "L", "L1": "L", "L2": "L", "R0": "R", "R1": "R", "R2": "R", "bulk": "bulk"}
C = {t: [int(x["c"]) for x in sorted(F["looks"][t], key=lambda x: int(x["j"]))] for t in TYPES}
ST = max(2, int(opt["--stages"]))
JA = f"{OUT}/jobs_all.txt"
r = subprocess.run([PY, "-I", "-B", f"{KIT}/make_c105_jobs.py", FP, JA], capture_output=True, text=True)
assert r.returncode == 0, r.stderr[-500:]
LINES = [l.split() for l in open(JA) if l.strip()]
assert [t[11] for t in LINES[:3]] == ["bulk", "L", "R"], "the list does not start bulk c0, L c0, R c0"


def oracle(k, c):
    seq = []
    for j in range(3):
        if k <= c[j]:
            return seq + [(j + 1, "accept")]
        if j < 2 and k <= c[2]:
            seq.append((j + 1, "continue"))
        else:
            return seq + [(j + 1, "fail")]
    return seq


ORDER = {t: [i for i, l in enumerate(LINES) if t in l[12].split(",")] for t in TYPES}   # registered order (all dealt whole)
NCH1 = {t: int(sorted(F["looks"][t], key=lambda x: int(x["j"]))[0]["chunks"]) for t in TYPES}


def planted_set(ks, late=False):
    """(file, s, type) of the planted bads: k bads of type t at the start of its registered order (s = 0.. in each of
    its first chunks), or with late in the last chunks of its look-1 prefix; and stage 1's cut: every early planted
    line, at least the first three lines"""
    pl, last = set(), 2
    for t, k in ks.items():
        c0 = NCH1[t] - -(-k // CH) if late else 0
        for i in range(k):
            li = ORDER[t][c0 + i // CH]
            pl.add((os.path.basename(LINES[li][2]), i % CH, t))
            last = last if late else max(last, li)
    return pl, last + 1


def write_chunk(path, t, pl, allbad=False):
    tg = t[12].split(",")
    with open(path, "x") as g:
        for s in range(CH):
            pt = [{"type": x, "flag": allbad or (os.path.basename(t[2]), s, x) in pl, "long": False} for x in tg]
            g.write(json.dumps({"q": F["q"], "L": F["L"], "R": F["R"], "Rm": F["Rm"], "mband": F["mband"], "frame": t[11],
                                "targets": tg, "seed": int(t[14]), "s": s, "per_target": pt}) + "\n")


def scenario(name, ks, sealed=False, late=False):
    S = f"{OUT}/{name}"
    q, res, ld = f"{S}/queue", f"{S}/runs/machine00/res_c105", f"{S}/looks"
    os.makedirs(q)
    os.makedirs(res)
    with open(f"{q}/machine00.jobs", "x") as g:
        g.write("".join(" ".join(t) + "\n" for t in LINES))
    pl, c1 = planted_set(ks, late)
    small = [t for t in TYPES if sum(1 for i in ORDER[t] if i < c1) >= NCH1[t]]
    if late and any(LINES[i][2].endswith(f) for f, _, _ in pl for i in range(c1)):
        small.append("late bads inside stage 1")
    if small:                                                  # the oracle needs every look-1 prefix open after stage 1
        return False, f"design too small: stage 1 ({c1} lines) completes the look-1 prefix of {small}"
    if sealed:
        os.makedirs(f"{res}/sealed")
        write_chunk(f"{res}/sealed/{os.path.basename(LINES[0][2])}", LINES[0], pl, allbad=True)
    N = len(LINES)
    cuts = [c1] + [c1 + (N - c1) * i // (ST - 1) for i in range(1, ST)]
    done, log = 0, []
    for cut in cuts:
        for t in LINES[done:cut]:
            write_chunk(f"{res}/{os.path.basename(t[2])}", t, pl)
        done = cut
        r = subprocess.run([PY, "-I", "-B", f"{KIT}/look_c105.py", FP, JA, q, f"{S}/runs", ld], capture_output=True, text=True)
        log.append(f"stage {cut}/{N} look rc {r.returncode}\n{r.stdout}{r.stderr}")
        if r.returncode != 0:
            break
        st = r.stdout.rsplit("STATE ", 1)[-1]
        if " FAIL" in st or all(f"{t}:accepted" in st for t in TYPES):
            break
    open(f"{S}/look.log", "x").write("".join(log))
    dec = [l.split() for l in open(f"{ld}/decisions.log")] if os.path.exists(f"{ld}/decisions.log") else []
    why = []
    want_fail = any(oracle(ks.get(t, 0), C[t])[-1][1] == "fail" for t in TYPES)
    for t in TYPES:
        got = [(int(p[2]), p[3]) for p in dec if p[1] == t]
        want = oracle(ks.get(t, 0), C[t])
        if not (want_fail and t not in ks):                    # after a FAIL the unplanted types may stay open
            if got != want:
                why.append(f"{t} {got} != {want}")
        first = [p for p in dec if p[1] == t and p[3] != "accept"][:1]
        how = "(complete)" if late and C[t][0] >= 0 else "(curtailed)"   # late bads appear only with the complete
        #                                       look-1 prefix; with c_1 = -1 a count of 0 already continues, curtailed
        if first and t in ks and ks[t] > C[t][0] and first[0][-1] != how:
            why.append(f"{t} first decision not {how}")
    if os.path.exists(f"{ld}/FAIL") != want_fail:
        why.append("FAIL file")
    E = json.load(open(f"{q}/eligible.json"))
    if E["bulk"]["open"] or E["sides"]["L"]["open"] or E["sides"]["R"]["open"]:
        why.append("eligible.json not closed")
    if extra and not want_fail:
        m = subprocess.run([PY, "-I", "-B", f"{KIT}/merge_c105.py", FP, f"{S}/merged", res], capture_output=True, text=True)
        if m.returncode != 0 or os.path.exists(f"{S}/merged/sealed"):
            why.append(f"merge rc {m.returncode}")
        else:
            a = subprocess.run([PY, "-I", "-B", f"{KIT}/an_cert_c105.py", FP, f"{S}/merged", "--dealt", f"{q}/machine00.jobs",
                                "--sums", f"{S}/merged.SHA256SUMS", "--kit-log", f"{ld}/decisions.log"],
                               capture_output=True, text=True)
            open(f"{S}/an_cert.out", "x").write(a.stdout + a.stderr)
            if a.returncode != 0:
                why.append(f"an_cert rc {a.returncode}")
    return not why, "; ".join(why) or f"{len(dec)} decisions as the oracle"


k1 = {t: max(C[t][0], 0) for t in TYPES}
SCEN = {"A": (k1, True, False), "B": ({t: C[t][0] + 1 for t in TYPES}, False, False),
        "C": ({t: C[t][1] + 1 for t in TYPES}, False, False), "D": ({"bulk": C["bulk"][2] + 1}, False, False),
        "E": ({"R1": C["R1"][2] + 1}, False, False), "F": ({t: C[t][0] + 1 for t in TYPES}, False, True)}
run = [opt["--scenario"]] if opt["--scenario"] else list(SCEN)
hdr = f"#final sha256={sha(FP)} look sha256={sha(f'{KIT}/look_c105.py')} make sha256={sha(f'{KIT}/make_c105_jobs.py')}"
if extra:
    hdr += f" merge sha256={sha(f'{KIT}/merge_c105.py')} an_cert sha256={sha(f'{KIT}/an_cert_c105.py')}"
rows, nok = [], 0
for s in run:
    ks, sealed, late = SCEN[s]
    ok, detail = scenario(s, ks, sealed, late)
    nok += ok
    rows.append(f"{s}\t{'ok' if ok else 'FAIL'}\t{detail}")
    print(rows[-1])
cs = lambda t: ",".join(str(x) for x in C[t])  # noqa: E731
tail = (f"LOOKTEST {nok}/{len(run)} ok L={F['L']} levels={F.get('levels', '?')} n={F['n']['bulk']},{F['n']['L0']} "
        f"c_bulk={cs('bulk')} c_edge={cs('L0')}")
with open(f"{OUT}/LOOKTEST_SUMMARY.txt", "x") as g:
    g.write(hdr + "\n" + "\n".join(rows) + "\n" + tail + "\n")
print(tail)
sys.exit(0 if nok == len(run) else 1)
