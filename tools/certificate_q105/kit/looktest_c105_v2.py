"""looktest_c105_v2.py = looktest_c105.py (REDACTED_SHA) for the dealing-order bulk (REDACTED_NAME's RULING REDACTED_SHA m5 rule (b); REDACTED_NAME
desk, written by successor REDACTED_NAME): it runs look_c105_v2.py (and, for --extra, an_cert_c105_v2.py with --queue and
--go-halt); every scenario writes the dealing ledger queue/assigned.txt beside queue/machine00.jobs (A-F: "<i> 0" in list order,
so their orders are v1's) and a go-halt log (launch = the scenario's start); and it adds scenario G, the straggler
(REDACTED_NAME's condition 3): the bulk-only lines and the R lines are dealt in list order without riders on the side lines, L's
look-1 lines (E) too, and the L lines past L's look-1 boundary that L's types still need (H) are held back and dealt last,
with the bulk rider, at the end of the ledger. Planted: bulk c_1 + 1 bads in its first ledger chunks, L0 c_1 + 1 in its
first chunks, and c_3 + 1 bulk bads in H's riders. Chunks complete in four stages: the planted bulk chunks (a curtailed
bulk look 1), the rest but E and H (the bulk's look-2 decision), E (L's look-1 decisions), H. Checked: every type's
decisions equal the oracle on ledger-order counts (H's riders past the bulk's last look), L0's look-1 decision is logged
after the bulk's look-2 decision, and the oracle on list-order counts differs (else "G does not discriminate"); with
--extra, an_cert_c105_v2.py on the merge reproduces every decision and accepts (exit 0), and with the same lines in a
list-order ledger it does not (exit 5).
C-LOOKTEST harness (REG_q105 Sec. 8 row 17; REDACTED_NAME desk, written by successor REDACTED_NAME): the pinned look program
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
usage: looktest_c105_v2.py FINAL_JSON KIT_DIR OUT_DIR [--scenario A|B|C|D|E|F|G] [--stages N] [--extra]
  KIT_DIR: the c105_q folder with look_c105_v2.py and make_c105_jobs.py (and merge_c105.py, an_cert_c105_v2.py for --extra);
  OUT_DIR must not exist and is the only folder written."""
import json, os, re, sys, glob, hashlib, subprocess, time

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
    return oracle_k([k, k, k], c)


def oracle_k(ks, c):
    """the decisions on per-look counts ks (k_1 <= k_2 <= k_3)"""
    seq = []
    for j in range(3):
        if ks[j] <= c[j]:
            return seq + [(j + 1, "accept")]
        if j < 2 and ks[j] <= c[2]:
            seq.append((j + 1, "continue"))
        else:
            return seq + [(j + 1, "fail")]
    return seq


def go_halt(S):
    """a go-halt log whose launch is now (every decision of the scenario comes after it)"""
    t = int(time.time())
    with open(f"{S}/go_halt.txt", "x") as g:
        g.write(f"# go_halt t105 launch {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(t))} halt_h 100 halt_epoch {t + 360000}\n")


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
    go_halt(S)
    with open(f"{q}/machine00.jobs", "x") as g:
        g.write("".join(" ".join(t) + "\n" for t in LINES))
    with open(f"{q}/assigned.txt", "x") as g:
        g.write("".join(f"{i} 0\n" for i in range(len(LINES))))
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
        r = subprocess.run([PY, "-I", "-B", f"{KIT}/look_c105_v2.py", FP, JA, q, f"{S}/runs", ld], capture_output=True, text=True)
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
            a = subprocess.run([PY, "-I", "-B", f"{KIT}/an_cert_c105_v2.py", FP, f"{S}/merged", "--queue", q,
                                "--sums", f"{S}/merged.SHA256SUMS", "--kit-log", f"{ld}/decisions.log", "--go-halt", f"{S}/go_halt.txt"],
                               capture_output=True, text=True)
            open(f"{S}/an_cert.out", "x").write(a.stdout + a.stderr)
            if a.returncode != 0:
                why.append(f"an_cert rc {a.returncode}")
    return not why, "; ".join(why) or f"{len(dec)} decisions as the oracle"


def scenario_g():
    """G, the straggler (see the docstring)"""
    S = f"{OUT}/G"
    q, res, ld = f"{S}/queue", f"{S}/runs/machine00/res_c105", f"{S}/looks"
    NCH = {t: [int(x["chunks"]) for x in sorted(F["looks"][t], key=lambda x: int(x["j"]))] for t in TYPES}
    kb, kl, kg = C["bulk"][0] + 1, C["L0"][0] + 1, C["bulk"][2] + 1
    want = {t: oracle(0, C[t]) for t in TYPES}
    want["bulk"], want["L0"] = oracle(kb, C["bulk"]), oracle(kl, C["L0"])
    last = {t: NCH[t][want[t][-1][0] - 1] for t in TYPES}         # chunks up to each type's last decided look
    fn = lambda i: os.path.basename(LINES[i][2])  # noqa: E731
    chunk = lambda i: int(LINES[i][2].rsplit("_c", 1)[1][:-6])  # noqa: E731
    nL1 = NCH["L0"][0]
    deal, held = [], []                                          # (LINES index, dealt targets), ledger order
    for i, t in enumerate(LINES):
        if t[11] == "bulk":
            deal.append((i, ["bulk"]))
            continue
        ts = [x for x in (["L0", "L1", "L2"] if t[11] == "L" else ["R0", "R1", "R2"]) if chunk(i) < last[x]]
        if ts and t[11] == "L" and chunk(i) >= nL1:
            held.append((i, ts + ["bulk"]))
        elif ts:
            deal.append((i, ts))
    deal += held
    small = []
    if not (C["bulk"][0] < kb <= C["bulk"][1] and C["L0"][0] < kl <= C["L0"][1]):
        small.append("c_1 + 1 > c_2 for bulk or L0")
    if not held or len(held) * CH < kg:
        small.append(f"held-back L lines {len(held)} cannot hold {kg} bulk bads")
    bl = [i for i, ts in deal if "bulk" in ts]                     # the bulk in ledger order
    if sum(1 for t in LINES if t[11] == "bulk") < NCH["bulk"][1] or -(-kb // CH) >= NCH["bulk"][0]:
        small.append("the bulk-only lines do not complete the bulk's look-2 prefix, or the planted bulk chunks complete look 1")
    if small:
        return False, "design too small for G: " + "; ".join(small)
    pl = {(fn(bl[n // CH]), n % CH, "bulk") for n in range(kb)}
    l0 = sorted(i for i, ts in deal if "L0" in ts)
    pl |= {(fn(l0[n // CH]), n % CH, "L0") for n in range(kl)}
    hb = {(fn(held[n // CH][0]), n % CH, "bulk") for n in range(kg)}
    pl |= hb
    pb = [(f, s) for f, s, t in pl if t == "bulk"]
    kled = [sum(1 for f, s in pb if f in {fn(i) for i in bl[:NCH["bulk"][j]]}) for j in range(3)]
    bls = sorted(bl)
    klst = [sum(1 for f, s in pb if f in {fn(i) for i in bls[:NCH["bulk"][j]]}) for j in range(3)]
    why = []
    if oracle_k(kled, C["bulk"]) != want["bulk"]:
        why.append(f"ledger-order bulk counts {kled} do not give the oracle")
    if oracle_k(klst, C["bulk"]) == want["bulk"]:
        why.append(f"G does not discriminate: list-order bulk counts {klst} give the same decisions")
    os.makedirs(q)
    os.makedirs(res)
    go_halt(S)
    tok = {}
    for i, ts in deal:
        t = list(LINES[i])
        t[12] = ",".join(ts)
        tok[i] = t
    with open(f"{q}/machine00.jobs", "x") as g:
        g.write("".join(" ".join(tok[i]) + "\n" for i, _ in deal))
    with open(f"{q}/assigned.txt", "x") as g:
        g.write("".join(f"{i} 0\n" for i, _ in deal))
    E_ = {i for i, ts in deal if LINES[i][11] == "L" and "bulk" not in ts}
    H_ = {i for i, _ in held}
    s1 = set(bl[:-(-kb // CH)])
    stages = [s1, {i for i, _ in deal} - s1 - E_ - H_, E_, H_]
    log = []
    for n, st in enumerate(stages, 1):
        for i in sorted(st):
            write_chunk(f"{res}/{fn(i)}", tok[i], pl)
        r = subprocess.run([PY, "-I", "-B", f"{KIT}/look_c105_v2.py", FP, JA, q, f"{S}/runs", ld], capture_output=True, text=True)
        log.append(f"stage {n} ({len(st)} chunks) look rc {r.returncode}\n{r.stdout}{r.stderr}")
        if r.returncode != 0:
            why.append(f"look rc {r.returncode} at stage {n}")
            break
    open(f"{S}/look.log", "x").write("".join(log))
    dec = [l.split() for l in open(f"{ld}/decisions.log")] if os.path.exists(f"{ld}/decisions.log") else []
    for t in TYPES:
        got = [(int(p[2]), p[3]) for p in dec if p[1] == t]
        if got != want[t]:
            why.append(f"{t} {got} != {want[t]}")
    ib = [n for n, p in enumerate(dec) if p[1] == "bulk" and p[2] == "2"]
    il = [n for n, p in enumerate(dec) if p[1] == "L0" and p[2] == "1"]
    if not (ib and il and ib[0] < il[0]):
        why.append("L0's look-1 decision is not logged after the bulk's look-2 decision")
    if os.path.exists(f"{ld}/FAIL"):
        why.append("FAIL file")
    E = json.load(open(f"{q}/eligible.json")) if os.path.exists(f"{q}/eligible.json") else {"bulk": {"open": True}}
    if E["bulk"]["open"] or E["sides"]["L"]["open"] or E["sides"]["R"]["open"]:
        why.append("eligible.json not closed")
    if extra and not why:
        m = subprocess.run([PY, "-I", "-B", f"{KIT}/merge_c105.py", FP, f"{S}/merged", res], capture_output=True, text=True)
        if m.returncode != 0:
            why.append(f"merge rc {m.returncode}")
        else:
            ql = f"{S}/queue_listorder"
            os.makedirs(ql)
            with open(f"{ql}/machine00.jobs", "x") as g:
                g.write("".join(" ".join(tok[i]) + "\n" for i in sorted(tok)))
            with open(f"{ql}/assigned.txt", "x") as g:
                g.write("".join(f"{i} 0\n" for i in sorted(tok)))
            rc = {}
            for nm, qq in (("ledger", q), ("listorder", ql)):
                a = subprocess.run([PY, "-I", "-B", f"{KIT}/an_cert_c105_v2.py", FP, f"{S}/merged", "--queue", qq,
                                    "--sums", f"{S}/merged.SHA256SUMS", "--kit-log", f"{ld}/decisions.log", "--go-halt", f"{S}/go_halt.txt"],
                                   capture_output=True, text=True)
                open(f"{S}/an_cert_{nm}.out", "x").write(a.stdout + a.stderr)
                rc[nm] = a.returncode
            if rc != {"ledger": 0, "listorder": 5}:
                why.append(f"an_cert rc ledger {rc['ledger']} (want 0), list-order ledger {rc['listorder']} (want 5)")
    return not why, "; ".join(why) or (f"{len(dec)} decisions as the oracle; bulk counts ledger {kled} list {klst}; "
                                       f"held-back L lines {len(held)} at the ledger end")


k1 = {t: max(C[t][0], 0) for t in TYPES}
SCEN = {"A": (k1, True, False), "B": ({t: C[t][0] + 1 for t in TYPES}, False, False),
        "C": ({t: C[t][1] + 1 for t in TYPES}, False, False), "D": ({"bulk": C["bulk"][2] + 1}, False, False),
        "E": ({"R1": C["R1"][2] + 1}, False, False), "F": ({t: C[t][0] + 1 for t in TYPES}, False, True)}
run = [opt["--scenario"]] if opt["--scenario"] else list(SCEN) + ["G"]
assert all(s in SCEN or s == "G" for s in run), ("scenario", run)
hdr = f"#final sha256={sha(FP)} look sha256={sha(f'{KIT}/look_c105_v2.py')} make sha256={sha(f'{KIT}/make_c105_jobs.py')}"
if extra:
    hdr += f" merge sha256={sha(f'{KIT}/merge_c105.py')} an_cert sha256={sha(f'{KIT}/an_cert_c105_v2.py')}"
rows, nok = [], 0
for s in run:
    if s == "G":
        ok, detail = scenario_g()
    else:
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
