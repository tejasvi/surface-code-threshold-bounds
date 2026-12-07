"""Generator of the q = .104 certificate's kit FINAL JSON (REDACTED_NAME's REG_q104, final template v7 REDACTED_SHA; REDACTED_NAME's request of
8 Nov 18:43Z).  The Stage 2 generator code_s2/kit/make_s2_design.py and the margin study's code_m103/kit/make_m103_design.py
at the one registered point, with the design read from Command 2'''s output exactly as REDACTED_NAME's fill_reg_q104_v2.py
(REDACTED_SHA) reads it, the seed block from REDACTED_NAME's draw record, the per-type looks and c_j, and the run halt of REG Sec. 6.
It writes the FINAL JSON pw_s3_c104_FINAL.json and its freeze package in PD (REDACTED_NAME/cert104/c104/prereg_c104/):
  - the q = .102 FINAL's program fields carried over unchanged (as at q = .103 and in the pilot and Stage 2), the frame
    text with the registered (L, R);
  - the design (REG Sec. 0, 4): from the Command 2'' output's "selected:" line and its last "DECISION:" line, parsed with
    the fill's regexes and checked against each other: L, R = 1.5L - 1 = Rm, mband = R + 1, bulk n and edge n, n_max,
    the looks n_1 / n_2 / n_3 and c_1 / c_2 / c_3 per row, recomputed with cert_rule_q104_v6c.py's own nmax, looks and
    kmax (REDACTED_SHA, imported; c_j = kmax at 1e-9/3) with every union sum sum_j BinomCDF(c_j; n_j, eps*) <= 1e-9; the
    seven types bulk, L0, L1, L2, R0, R1, R2 (bulk's row for bulk, the edge row for each edge type), chunks of 40,
    chunks 0 .. n_max/40 - 1 per type, each look at n_j / 40 chunks;
  - the seed block (REG Sec. 4): seed = seed_base + 10^6 x i_t + chunk, seed_base from REDACTED_NAME's draw record (JSON with
    "seed_base" and "draws"), its block [seed_base, seed_base + 7 x 10^6) re-checked here against the 50 ranges of
    seed_list_m103.tsv (REDACTED_SHA) and the margin study's arms; C-SEED's verdict must name this base;
  [internal cost accounting omitted]
    [internal cost accounting omitted]
    from the two cost_END files and the --tokens file Command 2'' read, as the fill computes them (the same float sums in
    [internal cost accounting omitted]
    T_REST from cert_rule_q104_v6c.py, and the fail-safe ages halt.fail_safe (REDACTED_NAME's values; ops_v3/c104_keeper.sh and
    ops_v3/c104_go_halt.sh read these fields);
  - the launch gates (REG Sec. 8): REDACTED_NAME's machine-readable list (launch_gates_q104.json, from the filled REG's table)
    copied into the FINAL with the sha256 of every pre-freeze run-scope verdict file (gates/<FILE>, copied from GD with
    its evidence file); its 21 names equal, in order, the names of the template's Sec. 8 table with {{L}} filled (read
    here from the template, by program); check_gates_v2.py FINAL PD --phase pre must pass, otherwise the FINAL is renamed
    pw_s3_c104_FINAL.json.REFUSED and neither DESIGN_SHA256 nor the freeze list is written;
  - MemoryMax per type from the frozen C-G6@<L> verdict line, at most 64 jobs and a MemoryMax sum <= 2650 GiB per box;
    the limits 86,400 / 3,600 / 2,700 s; the launch order interleaving the seven types; the result dir res_c104; the look
    program c104_q/look_c104.py, the merge program c104_q/merge_c104.py, the analysis program c104_q/an_cert_c104.py with
    its command line and the replay program c104_q/replay_q.py, by sha (REG Sec. 2, 7; REDACTED_NAME B4.144 A1), with eps*_t,
    alpha_type and alpha_look for the analysis program;
  - the snapshot code_c104/ (this generator's own tree: the mpk2 tree's files byte-identical, the runner c104_q/, the
    gate kit gatekit/, the kit), its box files and their sha256 (kit/ and gatekit/ stay on REDACTED_NAME); the gate session's kit
    holds the snapshot's gate scripts byte for byte (asserted);
  - the REG manifest (REDACTED_NAME's, with its OTS stamp) and the files it lists that the kit reads (the gate list), the
    Command 2'' output and script, its two cost_END files and its --tokens file, the seed draw record, and the kit
    manifest of C-FREEZE (the snapshot's SHA256SUMS and the look, merge and analysis programs, with its own OTS stamp),
    checked (reg/);
  - the mpk2 tree's pinned records (pins/) for C-PINS on each box; the host00 platform records and the V1 canary shas
    (C-PLAT, C-CAN);
  - PD/DESIGN_SHA256 and PD/ots_freeze/SHA256SUMS (every file above), to be OTS-stamped before the first chunk.
  Every package file and the dirs PD, gates/, pins/ and reg/ are read-only from the generator on, ots_freeze/ from its
  stamp on.
usage (COSTS = COST_PILOT COST_S2 TOKENS: the pilot's and Stage 2's cost_END files and the --tokens file Command 2'' read):
  python -I -B code_c104/kit/make_c104_design.py --checked TEXT CMD2_OUT SEED_RECORD REG_MANIFEST GATE_LIST COSTS
        FINAL into prereg_c104/ (TEXT = REDACTED_NAME's check, kept as candidate_check)
  python -I -B code_c104/kit/make_c104_design.py --candidate CMD2_OUT SEED_RECORD REG_MANIFEST GATE_LIST COSTS
        CANDIDATE-NOT-A-REGISTRATION into prereg_c104_candidate_<time>/
  python -I -B RUN/code_c104/kit/make_c104_design.py --synthetic RUN CMD2_OUT SEED_RECORD COSTS
        TEST-NOT-A-REGISTRATION at a (synthetic) Command 2'' design, into RUN/Wsyn/prereg_c104/: the gate list
        RUN/gates_syn/launch_gates_SYN.json with RUN/gates_syn/ verdicts (TEST fixtures), no REG or kit manifest, canary/
        from RUN
  python -I -B RUN/code_c104/kit/make_c104_design.py --test RUN
        TEST-NOT-A-REGISTRATION at L 16 (R 23), chunk 4, n_max 32 (bulk) / 16 (edges), looks at chunks 4/6/8 (c 0/1/2)
        and 2/3/4 (c 0/0/1), seeds 9,798,700,000 + 10,000 i_t + chunk, NW 6, watchdog 3600 / 600 / 120 s, the gate list
        RUN/gates/launch_gates_TEST.json with RUN/gates/ verdicts, canary/ from RUN; the TEST package dirs stay writable"""
import json, hashlib, datetime, sys, os, re, shutil, subprocess, importlib.util

SUB = "REDACTED_PATH"
WM = f"{SUB}/REDACTED_NAME"
CB = f"{WM}/cert104/c104"
SNAP = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
TREE = f"{SUB}/REDACTED_NAME/r2m_tree_q103/code_q103mpk2_20261106"
TREE_SUMS = "REDACTED_SHA256"
PINS = {"tree_manifest": (TREE + ".SHA256SUMS", TREE_SUMS),
        "freeze": (TREE + ".FREEZE.txt", "REDACTED_SHA256"),
        "build": (TREE + ".BUILD_libndkw_skew3r.txt", "REDACTED_SHA256"),
        "build_sums": (TREE + ".BUILD.SHA256SUMS", "REDACTED_SHA256")}
Q102 = (f"{WM}/cert102/prereg_q102/pw_s3_q102_FINAL.json", "REDACTED_SHA")
P2 = f"{WM}/cert102/prereg_q102"
GUARD = ("REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py", "c2217ca1")
L4 = f"{SUB}/REDACTED_NAME/reg104"
CMD2_SCRIPT = (f"{L4}/cert_rule_q104_v6c.py", "REDACTED_SHA256")
TEMPLATE = (f"{L4}/REG_q104_TEMPLATE_v7.md", "REDACTED_SHA256")
SEED_LIST = (f"{WM}/m103/an/mseed_20261108T141719Z/seed_list_m103.tsv",
             "REDACTED_SHA256")
MARGIN_ARMS = (9810600000, 9812807499)
KIT_MAN = (f"{CB}/kit_manifest/SHA256SUMS_c104_kit.txt", f"{CB}/kit_manifest/SHA256SUMS_c104_kit.txt.ots")
GATE_KIT = f"{CB}/gate_session/kit_c104/SHA256SUMS"
TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
RUNNER = ["make_c104_jobs.py", "sched_c104.py", "c104_launch.sh", "box_gates_c104.py", "verify_box_c104.py",
          "check_gates_v2.py", "merge_c104.py", "ots_check_c104.py", "sync_to_box_c104.sh", "look_c104.py", "an_cert_c104.py",
          "replay_q.py"]
GATEKIT = ["job_gc104.sh", "drive_gc104.sh", "sum_gc104.py", "mk_gate_kit_c104.sh", "gate_session_c104.sh",
           "gate_finish_c104.sh", "drv_gate_c104.sh"]
KIT = ["make_c104_design.py", "make_snapshot_c104.sh", "test_c104_local.sh", "trun_c104.sh", "verdict_c104.py",
       "draw_seed_c104.py", "vsuite_c104.sh", "v1_battery_c104.sh", "test_v5r2_c104.py", "test_look_c104.py"]
FLEET = ["host01", "host03"] + [f"host{i:02d}" for i in range(5, 22)] + ["host22"]
CANARY = {"v1_replay_r.py": "ee9768c2", "v1_replay_r.py@code_r2": "c619cb73"}   # q = .102's registered canary outputs
CANARY_ARGS = ["0.102", "8", "15", "15", "16", "60", "777"]
OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
stamp = now.replace("-", "").replace(":", "")


def ots_digest(p):
    o = open(p, "rb").read()
    return o[33:65].hex() if o[:31] == OTS_MAGIC and o[31:33] == b"\x01\x08" and len(o) >= 65 else None


def num_list(s):
    return [int(x) for x in re.findall(r"\d+", s)]


FAIL_SAFE = {"box_age_s": 3600, "tokens_warn_s": 8100, "tokens_age_s": 16200, "tokens_launch_s": 1800}


def reg_ages(text):
    """the three registered fail-safe ages of a filled REG_q104 (Sec. 6 FS_BOX_AGE and FS_TOK_AGE, Sec. 8 TOKSINCE_MAX_AGE:
    "N h", "N h M min" or "N min") in seconds, checked against FAIL_SAFE (REDACTED_NAME B4.152 n1); None and the reason if not"""
    t = re.sub(r"\s+", " ", text)
    age = r"([0-9]+ h(?: [0-9]+ min)?|[0-9]+ min)"
    got = {}
    for k, rx in (("[internal cost accounting omitted]", r"[internal cost accounting omitted]" + age), ("[internal cost accounting omitted]", r"[internal cost accounting omitted]" + age),
                  ("[internal cost accounting omitted]", r"[internal cost accounting omitted]" + age + " [internal cost accounting omitted]")):
        ms = set(re.findall(rx, t))
        if len(ms) != 1:
            return None, f"{k}: {len(ms)} distinct registered values in the REG text"
        v = ms.pop()
        h, mm = re.search(r"([0-9]+) h", v), re.search(r"([0-9]+) min", v)
        got[k] = 3600 * int(h.group(1) if h else 0) + 60 * int(mm.group(1) if mm else 0)
    bad = {k: (v, FAIL_SAFE[k]) for k, v in got.items() if v != FAIL_SAFE[k]}
    return got, (f"the REG's ages differ from the kit's: {bad}" if bad else None)


mode = sys.argv[1] if len(sys.argv) > 1 else ""
A = sys.argv[2:]
if mode == "--check-reg-ages":                      # the kit TEST of the check below (no registration)
    got, why = reg_ages(open(A[0]).read())
    print(f"REG ages {got}: " + ("match the kit's halt.fail_safe" if why is None else f"REFUSED: {why}"))
    sys.exit(0 if why is None else 8)
assert ((mode == "--test" and len(A) == 1) or (mode == "--synthetic" and len(A) == 6) or (mode == "--candidate" and len(A) == 7)
        or (mode == "--checked" and len(A) == 8)), ("mode: --test RUN | --synthetic RUN CMD2_OUT SEED_RECORD COSTS | --candidate "
                                                     "CMD2_OUT SEED_RECORD REG_MANIFEST GATE_LIST COSTS | --checked TEXT CMD2_OUT "
                                                     "... COSTS (COSTS = COST_PILOT COST_S2 TOKENS)")
test, syn, cand = mode == "--test", mode == "--synthetic", mode == "--candidate"
real = not (test or syn)
if test or syn:
    RUN = os.path.abspath(A[0])
    assert SNAP == f"{RUN}/code_c104", ("a TEST runs the generator of its own snapshot", SNAP)
    W_, G_ = ("W", "gates") if test else ("Wsyn", "gates_syn")    # a TEST and a synthetic registration side by side in RUN
    PD, BB, GD, CAN = f"{RUN}/{W_}/prereg_c104", f"{RUN}/{W_}", f"{RUN}/{G_}", f"{RUN}/canary"
    GLIST = f"{GD}/launch_gates_{'TEST' if test else 'SYN'}.json"
else:
    assert SNAP == f"{CB}/code_c104", ("the FINAL / candidate is built by the frozen snapshot code_c104/", SNAP)
    PD = f"{CB}/prereg_c104_candidate_{stamp}" if cand else f"{CB}/prereg_c104"
    BB, GD, CAN = "REDACTED_PATH/c104", f"{CB}/gates", f"{CB}/canary"
assert not os.path.exists(f"{PD}/pw_s3_c104_FINAL.json"), "a registration already exists in " + PD
cmd2_out, seed_rec = (A[1], A[2]) if syn else (A[0], A[1]) if cand else (A[1], A[2]) if mode == "--checked" else (None, None)
reg_man, glist_real = ((A[2], A[3]) if cand else (A[3], A[4])) if real else (None, None)
cost_end, tokens_f = ((A[3:5], A[5]) if syn else (A[4:6], A[6]) if cand else (A[5:7], A[7])) if not test else (None, None)
if real:
    GLIST = os.path.abspath(glist_real)

# --- the design: from Command 2'''s output as fill_reg_q104_v2.py reads it (non-TEST), or the TEST sizes
halt = None
if test:
    L, ch = 16, 4
    NMAX = {"bulk": 32, "edge": 16}
    LOOKS = {"bulk": ([16, 24, 32], [0, 1, 2]), "edge": ([8, 12, 16], [0, 0, 1])}
    NREQ = {"bulk": 24, "edge": 12}
    base, step = 9_798_700_000, 10_000
    nw, wd = 6, (3600, 600, 120)
    halt = dict(worst_usd=100, spent_usd=0.0, tokens_so_far_usd=0.0, tokens_usd=636.0, t_rest_usd=636.0, price=4.53)
    eps_d, a_type, a_look, test_thr = {t: (3.29e-4 if t == "bulk" else 9.87e-4) for t in TYPES}, 1e-9, 1e-9 / 3, True
    risk, cmd2 = None, None
else:
    assert sha(CMD2_SCRIPT[0]) == CMD2_SCRIPT[1], "cert_rule_q104_v6c.py differs from its pin"
    spec = importlib.util.spec_from_file_location("cr", CMD2_SCRIPT[0])
    C = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(C)
    lines = [l.rstrip("\n") for l in open(cmd2_out)]
    sel = [l.strip() for l in lines if l.strip().startswith("selected:")]
    dec = [l for l in lines if l.startswith("DECISION:")]
    assert len(sel) == 1 and dec and dec[-1].startswith("DECISION: L = "), "no single 'selected:' line or the last DECISION is not a selection"
    s, dl = sel[0], dec[-1]
    m = re.fullmatch(r"selected: L (\d+), bulk n (\d+) \(n_max (\d+), looks ([\[\(][\d, ]+[\]\)]), c ([\[\(][\d, ]+[\]\)])\), "
                     r"edge n (\d+) \(n_max (\d+), looks ([\[\(][\d, ]+[\]\)]), c ([\[\(][\d, ]+[\]\)])\); risk ([\d.]+); "
                     r"[internal cost accounting omitted]", s)
    md = re.fullmatch(r"DECISION: L = (\d+) \(R = (\d+)\), bulk n = (\d+), edge n = (\d+) per type, risk ([\d.]+); worst case "
                      r"\$([\d,]+), total \$([\d,]+) <= \$10,000: to REDACTED_NAME for GO, then into REG_q104", dl)
    assert m and md, "the 'selected:' or DECISION line does not have Command 2'''s form"
    L, nb, nmb, lb, cb, ne, nme, le, ce, risk = (int(m[1]), int(m[2]), int(m[3]), num_list(m[4]), num_list(m[5]), int(m[6]),
                                                 int(m[7]), num_list(m[8]), num_list(m[9]), m[10])
    wbh, wusd, spent_s, tok_s, tot = int(m[11]), int(m[12].replace(",", "")), m[13], m[14], m[15]
    R0 = int(1.5 * L - 1)
    assert (int(md[1]), int(md[2]), int(md[3]), int(md[4]), md[5], int(md[6].replace(",", "")), md[7]) == (L, R0, nb, ne, risk, wusd, tot), \
        "the DECISION line and the 'selected:' line disagree"
    from scipy.stats import binom
    for tag, n, nm, lk, cc, eps in (("bulk", nb, nmb, lb, cb, C.EPS["bulk"]), ("edge", ne, nme, le, ce, C.EPS["L0"])):
        jj, cj = C.looks(n, eps)
        assert C.nmax(n) == nm and list(jj) == lk and list(cj) == cc and lk[-1] == nm and nm % 40 == 0, (tag, "n_max, looks or c")
        assert [C.kmax(x, eps, 1e-9 / 3) for x in lk] == cc, (tag, "c_j differ from kmax at 1e-9/3")
        u = sum(binom.cdf(c, x, eps) for x, c in zip(lk, cc))
        assert u <= 1e-9, (tag, "union sum", u)
        assert all(x % 40 == 0 for x in lk), (tag, "a look is not a whole number of chunks", lk)
    assert all(C.EPS[t] == C.EPS["L0"] for t in TYPES[1:]), "the edge types' eps* differ"
    ch = 40
    NMAX = {"bulk": nmb, "edge": nme}
    LOOKS = {"bulk": (lb, cb), "edge": (le, ce)}
    NREQ = {"bulk": nb, "edge": ne}
    base, step = None, 1_000_000
    nw, wd = 64, (86400, 3600, 2700)
    # [internal cost accounting omitted]
    # "TOTAL box-h" line and the --tokens file's "TOTAL since" lines, the same float sums in the same order
    bhs = []
    for p in cost_end:
        mc = re.search(r"TOTAL box-h ([\d.]+)", open(p).read())
        assert mc, ("no TOTAL box-h line in a cost_END file", p)
        bhs.append(float(mc.group(1)))
    spent = sum(C.CONT * C.PRICE * b + C.VALID for b in bhs)
    tok = sum(float(x) for x in re.findall(r"[internal cost accounting omitted]", open(tokens_f).read()))
    assert f"${spent:,.0f}" == "$" + spent_s and f"${tok + C.T_REST:,.0f}" == "$" + tok_s, \
        ("[internal cost accounting omitted]",
         f"${spent:,.0f}", "$" + spent_s, f"${tok + C.T_REST:,.0f}", "$" + tok_s)
    halt = dict(worst_usd=wusd, spent_usd=spent, tokens_so_far_usd=tok, tokens_usd=tok + float(C.T_REST),
                t_rest_usd=float(C.T_REST), price=float(C.PRICE))
    eps_d, a_type, a_look, test_thr = {t: float(C.EPS[t]) for t in TYPES}, float(C.A_TYPE), float(C.A_LOOK), False
    cmd2 = {"file": os.path.abspath(cmd2_out), "sha256": sha(cmd2_out), "selected_line": s, "decision_line": dl,
            "script": CMD2_SCRIPT[0], "script_sha256": CMD2_SCRIPT[1], "worst_case_box_h": wbh, "risk": risk,
            "cost_end": [{"file": os.path.abspath(p), "sha256": sha(p), "box_h": b, "reg": f"reg/cost_end_{k}.txt"}
                         for p, b, k in zip(cost_end, bhs, ("pilot", "s2"))],
            "[internal cost accounting omitted]": {"[internal cost accounting omitted]": os.path.abspath(tokens_f), "[internal cost accounting omitted]": sha(tokens_f), "[internal cost accounting omitted]": tok,
                       "reg": "reg/tokens_cmd2.txt"}}
R = 3 * L // 2 - 1
row = lambda t: "bulk" if t == "bulk" else "edge"

# --- the seed block (non-TEST: the draw record, re-checked against the seed list and the margin arms)
seed_record = None
if not test:
    sr = json.load(open(seed_rec))
    base = int(sr["seed_base"])
    assert base >= 0 and len(sr["draws"]) >= 1 and int(sr["draws"][-1]["seed_base"]) == base, "the draw record's last draw is not seed_base"
    assert sha(SEED_LIST[0]) == SEED_LIST[1], "seed list"
    used = [(int(a), int(b)) for a, b, _ in (l.rstrip("\n").split("\t", 2) for l in open(SEED_LIST[0]) if l.strip() and not l.startswith("#"))]
    assert len(used) == 50, len(used)
    if sr.get("extra"):                             # the draw's EXTRA ranges (added before the freeze), at their recorded sha
        assert sha(sr["extra"]["file"]) == sr["extra"]["sha256"], "the draw's extra ranges file changed"
        used += [(int(a), int(b)) for a, b, _ in (l.rstrip("\n").split("\t", 2) for l in open(sr["extra"]["file"])
                                                    if l.strip() and not l.startswith("#"))]
    blk = (base, base + 7 * step - 1)
    clash = [r for r in used + [MARGIN_ARMS] if not (r[1] < blk[0] or r[0] > blk[1])]
    assert not clash, ("the seed block meets a used range", clash)
    seed_record = {"file": os.path.abspath(seed_rec), "sha256": sha(seed_rec), "draws": len(sr["draws"]), "block": list(blk)}
for t in TYPES:
    assert NMAX[row(t)] // ch <= step, ("seed ranges", t)

# --- the snapshot: the tree's files byte-identical, the runner, the gate kit and the kit, nothing else
snap = dict(reversed(l.split()) for l in open(f"{SNAP}/SHA256SUMS") if l.strip())
assert sha(TREE + ".SHA256SUMS") == TREE_SUMS, "the tree manifest"
tree = {p[2:] if p.startswith("./") else p: h for h, p in (l.split() for l in open(TREE + ".SHA256SUMS") if l.strip())}
for p, h in tree.items():
    assert snap.get(p) == h, ("tree file differs in the snapshot", p)
own = {f"c104_q/{f}" for f in RUNNER} | {f"gatekit/{f}" for f in GATEKIT} | {f"kit/{f}" for f in KIT}
extra = set(snap) - set(tree) - own
assert not extra and own <= set(snap), (sorted(extra)[:5], sorted(own - set(snap))[:5])
for p, h in snap.items():
    assert sha(f"{SNAP}/{p}") == h, ("snapshot file changed", p)

# --- the REG manifest, the kit manifest of C-FREEZE and the gate kit (FINAL / candidate)
REGF = {}
if real:
    assert ots_digest(reg_man + ".ots") == sha(reg_man), "the REG manifest's OTS stamp"
    rm = {os.path.basename(p.strip().lstrip("*")): h for h, p in (l.split(None, 1) for l in open(reg_man) if l.strip())}
    assert rm.get(os.path.basename(GLIST)) == sha(GLIST), "the gate list is not the REG manifest's"
    regs = [n for n in rm if re.fullmatch(r"REG_q104_v\d+\.md", n)]
    assert len(regs) == 1, ("the REG manifest does not list exactly one filled REG_q104_v<N>.md", regs)
    regp = os.path.join(os.path.dirname(os.path.abspath(reg_man)), regs[0])
    assert sha(regp) == rm[regs[0]], "the filled REG differs from its manifest line"
    got_ages, why = reg_ages(open(regp).read())
    assert why is None, ("the REG's fail-safe ages", why)
    REGF = {"reg_manifest": os.path.abspath(reg_man), "reg_manifest_ots": os.path.abspath(reg_man) + ".ots", "gates": GLIST}
    km = {p.strip(): h for h, p in (l.split(None, 1) for l in open(KIT_MAN[0]) if l.strip())}
    want_km = {f"{SNAP}/{p}": sha(f"{SNAP}/{p}") for p in ("SHA256SUMS", "c104_q/look_c104.py", "c104_q/merge_c104.py",
                                                           "c104_q/an_cert_c104.py")}
    assert km == want_km, ("the kit manifest is not the snapshot plus the look, merge and analysis programs", sorted(km),
                           sorted(want_km))
    assert ots_digest(KIT_MAN[1]) == sha(KIT_MAN[0]), "kit manifest OTS stamp"
    ks = {f: x for x, f in (l.split() for l in open(GATE_KIT) if l.strip())}
    for f in ("job_gc104.sh", "drive_gc104.sh", "sum_gc104.py", "drv_gate_c104.sh"):
        assert ks.get(f) == snap.get(f"gatekit/{f}"), ("gate kit file differs from the snapshot's", f)
    env = dict(l.strip().split("=", 1) for l in open(os.path.join(os.path.dirname(GATE_KIT), "GATE.env")) if "=" in l)
    assert env["GATE_Q"] == "0.104" and env["GATE_L"] == str(L), env

# --- the gate list: its 21 names = the template's Sec. 8 table with {{L}} filled, in order
gates = json.load(open(GLIST))
names = [g["name"] for g in gates]
assert sha(TEMPLATE[0]) == TEMPLATE[1], "template"
tt = open(TEMPLATE[0]).read()
sec8 = tt[tt.index("## 8. FINAL JSON and launch gates"):tt.index("## 9.")]
tnames = [x.replace("{{L}}", str(L)) for x in re.findall(r"^\| (C-[A-Za-z0-9@{}]+) \|", sec8, re.M)]
assert len(tnames) == 21 and names == tnames, ("the gate list differs from the template's Sec. 8 table", names, tnames)
BOXG = ("C-PINS", "C-PLAT", "C-CAN")
assert all((g["scope"] == "box") == (g["name"] in BOXG) for g in gates), "box scope is C-PINS, C-PLAT, C-CAN only"
pre_run = [g for g in gates if g["scope"] == "run" and g["phase"] == "pre"]
assert len(pre_run) == 18, len(pre_run)

# --- the gate verdicts (GD/<FILE> and its .evidence.txt) and what the FINAL takes from them
vfiles = {}
for g in pre_run:
    rel = g["file"]
    assert rel.startswith("gates/") and rel.endswith(".txt"), rel
    vfiles[rel] = f"{GD}/{os.path.basename(rel)}"
    vfiles[rel[:-4] + ".evidence.txt"] = f"{GD}/{os.path.basename(rel)[:-4]}.evidence.txt"
for p in vfiles.values():
    assert os.path.isfile(p), ("gate verdict file missing", p)
first = lambda name: open(vfiles[f"gates/{name}.txt"]).readline().rstrip("\n")
g6 = first(f"C-G6@{L}")
m6 = re.fullmatch(rf"PASS C-G6@{L} q=0\.104 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 K=3 types=7 samples=21 "
                  r"memorymax=(\d+(?:,\d+){6})", g6)
assert m6, g6
mem = dict(zip(TYPES, (int(x) for x in m6.group(1).split(","))))
assert all(1 <= v <= 2650 for v in mem.values()), mem
kit8 = sha(f"{SNAP}/SHA256SUMS")[:8]
assert re.fullmatch(rf"PASS C-G8 kit={kit8} stop=ok kill=ok", first("C-G8")), ("C-G8 is not of this kit", first("C-G8"))
assert re.fullmatch(rf"PASS C-KITTEST kit={kit8} steps=(\d+)/\1", first("C-KITTEST")), ("C-KITTEST is not of this kit", first("C-KITTEST"))
lk_txt = lambda r: ",".join(str(x) for x in LOOKS[r][0]) + ":" + ",".join(str(x) for x in LOOKS[r][1])
look8 = sha(f"{SNAP}/c104_q/look_c104.py")[:8]
assert re.fullmatch(rf"PASS C-LOOKTEST look={look8} bulk={lk_txt('bulk')} edge={lk_txt('edge')} cases=(\d+)/\1", first("C-LOOKTEST")), \
    ("C-LOOKTEST is not of this look program at these sizes", first("C-LOOKTEST"))
want_seed = (f"PASS C-SEED q=0.104 base={base} types=7 bulk_chunks={NMAX['bulk'] // ch} edge_chunks={NMAX['edge'] // ch} "
             "overlaps=0")
assert first("C-SEED") == want_seed, ("C-SEED does not name this block", first("C-SEED"), want_seed)
if real:
    hr, hk = sha(reg_man), sha(KIT_MAN[0])
    assert first("C-FREEZE") == f"PASS C-FREEZE reg={hr} reg_ots={hr} kit={hk} kit_ots={hk}", first("C-FREEZE")

# --- platform references and the V1 canary of this snapshot (host00)
plat_ref, plat2_ref = f"{P2}/platform_mainvm.json", f"{CAN}/platform_r2_main.json"
a, b = json.load(open(f"{P2}/platform_r2_mainvm.json")), json.load(open(plat2_ref))
for k in ("cpu_model", "python_sha256", "numpy", "scipy", "pymatching", "openblas_core", "numpy_dispatch_targets"):
    assert a.get(k) == b.get(k), ("platform_r2 differs from q = .102's", k)
la = {os.path.basename(p): h for p, h in a["libs_sha256"].items()}
lb2 = {os.path.basename(p): h for p, h in b["libs_sha256"].items()}
assert {k for k in set(la) | set(lb2) if la.get(k) != lb2.get(k)} <= {"libpmp.so", "libndkw_skew3r.so"}, "platform_r2 libraries"
canary = {}
for name, f in (("v1_replay_r.py", "v1r_main.txt"), ("v1_replay_r.py@code_r2", "v1r2_main.txt")):
    canary[name] = sha(f"{CAN}/{f}")
    assert canary[name].startswith(CANARY[name]), ("V1 canary differs from q = .102's", name)

# --- the freeze package's files besides the FINAL JSON and DESIGN_SHA256 (copied into PD; also box files)
pkg = {"platform_mainvm.json": plat_ref, "platform_r2_mainvm.json": plat2_ref, "code_c104.SHA256SUMS": f"{SNAP}/SHA256SUMS"}
pkg.update(vfiles)
pkg.update({"pins/" + os.path.basename(p): p for p, h in PINS.values()})
pkg["reg/" + os.path.basename(GLIST)] = GLIST
if not test:
    pkg["reg/cmd2_out.txt"] = os.path.abspath(cmd2_out)
    pkg["reg/seed_record.json"] = os.path.abspath(seed_rec)
    pkg["reg/" + os.path.basename(CMD2_SCRIPT[0])] = CMD2_SCRIPT[0]
    pkg["reg/cost_end_pilot.txt"], pkg["reg/cost_end_s2.txt"] = (os.path.abspath(p) for p in cost_end)
    pkg["reg/tokens_cmd2.txt"] = os.path.abspath(tokens_f)
if real:
    pkg.update({"reg/" + os.path.basename(p): p for p in (REGF["reg_manifest"], REGF["reg_manifest_ots"])})
    pkg.update({"reg/" + os.path.basename(p): p for p in KIT_MAN})
for k, (p, h) in PINS.items():
    assert sha(p) == h, ("pinned tree record", k)

# --- the registration
q102 = json.load(open(Q102[0]))
assert sha(Q102[0]).startswith(Q102[1])
d = {"name": "TEST-NOT-A-REGISTRATION" if (test or syn) else "CANDIDATE-NOT-A-REGISTRATION" if cand else "pw_s3_c104_FINAL"}
d["status"] = ("TEST registration of the q = .104 certificate kit (never a run; its seeds are never used)" if (test or syn) else
               f"CANDIDATE of the q = .104 certificate FINAL (code_c104), built {now} for REDACTED_NAME's check (never a run); the "
               "FINAL is this generator's output: only name, status, candidate_check and drafted differ" if cand else
               f"FINAL q = .104 certificate kit registration (code_c104), frozen {now} under REDACTED_NAME's REG_q104 (its manifest "
               "and OTS stamp in reg/); REDACTED_NAME's GO before any chunk; ots_freeze/SHA256SUMS is OTS-stamped before the first chunk.")
if mode == "--checked":
    d["candidate_check"] = A[0]
d["registration"] = {k: {"file": p, "sha256": sha(p)} for k, p in REGF.items()} if real else None
d["kit_manifest"] = ({"file": KIT_MAN[0], "sha256": sha(KIT_MAN[0]), "ots": KIT_MAN[1], "ots_digest": ots_digest(KIT_MAN[1])}
                     if real else None)
d["command2"] = cmd2
for k in ("eta", "wseed", "tie_eta", "clip_M", "stage1", "platform", "tie_rule", "certificate_mode", "gauge", "frame"):
    d[k] = q102[k]                                 # the registered program as at q = .102, q = .103, the pilot and Stage 2
fr = d["frame"]
span_txt = (f"at ({L}, {R}) the patch spans y in [2L - R - 1, 5L + R + 1) = [{2 * L - R - 1}, {5 * L + R + 1}), clear of the "
            f"rough sides' checks at y = 0 and 7L - 1 = {7 * L - 1}")
for x, y in (("(REG v1 Sec. 4; Addendum 2)", "(REG_q102 v1 Sec. 4; Addendum 2; carried over by REG_q103 v6 Sec. 2 and "
              "REG_q104 Sec. 1-2)"),
             ("(at (280, 419) the patch spans y in [2L - R - 1, 5L + R + 1) = [140, 1820), clear of the rough sides' checks "
              "at y = 0 and 7L - 1 = 1959)", f"({span_txt})")):
    assert fr.count(x) == 1, ("frame text", x[:40])
    fr = fr.replace(x, y)
d["frame"] = fr
d.update(q=0.104, K=2, L=L, R=R, Rm=R, mband=R + 1, D=4 + (2 * R) // L)
d["decoder"] = dict(q102["decoder"])
d["engine"], d["engines"], d["driver"], d["threads"] = "code_r2", ["code_r2"], "thr_driver.py", 3
d["engine_tree"] = {"dir": TREE, "manifest_sha256": TREE_SUMS}
d["types"], d["chunk"], d["phases"] = TYPES, ch, ["c104"]
d["n"] = {t: NREQ[row(t)] for t in TYPES}
d["n_max"] = {t: NMAX[row(t)] for t in TYPES}
d["chunks"] = {t: [0, NMAX[row(t)] // ch] for t in TYPES}
d["looks"] = {t: [{"j": j + 1, "n": LOOKS[row(t)][0][j], "chunks": LOOKS[row(t)][0][j] // ch, "c": LOOKS[row(t)][1][j]}
                  for j in range(3)] for t in TYPES}
for t in TYPES:
    assert all(x["n"] % ch == 0 for x in d["looks"][t]) and d["looks"][t][-1]["n"] == d["n_max"][t], (t, d["looks"][t])
d["eps_star"], d["alpha_type"], d["alpha_look"], d["test_thresholds"] = eps_d, a_type, a_look, test_thr
d["risk"] = risk
d["look_rule"] = ("REG_q104 Sec. 4: per type and sequential; type t is accepted at the first look j with k_t(n_j) <= c_j and "
                  "its sampling stops (an accepted type's count is never taken beyond its accepting look); a type not yet "
                  "accepted fails when the bad count over its complete registered-order prefix exceeds c_3, and one failed "
                  "type fails the certificate; looks only on complete registered-order prefixes (the look program "
                  "c104_q/look_c104.py on the keeper's pulled copies; the scheduler's hold-back at each type's next look "
                  "boundary, stop-on-accept and the futility stop, c104_q/sched_c104.py)")
d["seed_base"], d["seed_step_type"] = base, step
d["seed_rule"] = (f"seed = {base:,} + {step:,} x i_t + chunk, i_t = 0..6 for bulk, L0, L1, L2, R0, R1, R2; "
                  + ("TEST seeds" if (test or syn) else "REG Sec. 4: seed_base drawn from OS entropy (draw record), audited by C-SEED"))
d["seed_record"] = seed_record
d["memory_max_gb"], d["nw_per_box"] = mem, nw
d["memory_rule"] = ("MemoryMax per type = ceil(1.25 x peak RSS) of the K = 3 driver gate C-G6@<L> (gates/C-G6@<L>.txt); at "
                    "most nw_per_box jobs per box and a MemoryMax sum <= 2650 GiB (first fit in launch order); MemoryMax x1.5 "
                    "per failed attempt in a row, at most twice (c104_q/sched_c104.py)")
d["watchdog"] = {"job_maxsec": wd[0], "sample_maxsec": wd[1], "rerun_maxsec": wd[2],
                 "text": "REG Sec. 6, run rules as the pilot and Stage 2: a 3,600 s per-sample no-progress limit, one rerun at "
                         "2,700 s, then the stall line; an 86,400 s backstop per attempt; other failures: 3 attempts; a kit "
                         "fault (the g8 signatures) stops the run for a report (c104_q/sched_c104.py)"}
d["stall_line"] = ('{"q", "L", "R", "type", "seed", "s", "stalled": true, "flag": true}: counts as flagged and long (REG Sec. 4, '
                   "6); STALL_LIMIT at a box's 3rd stall line, keeper stop at 3 in total")
d["launch_order"] = {"key": "c / n_t (exact fractions) over the seven types, ties by type index",
                     "text": "fixed before launch (c104_q/make_c104_jobs.py): the seven types interleaved chunk by chunk so "
                             "every type reaches its look boundaries together; the box share is job j of the ordered list "
                             "on box j mod NB"}
d["halt"] = dict(halt, margin_usd=50.0, cap_usd=10000.0, live_threshold_usd=10000.0 - halt["t_rest_usd"],
                 fail_safe={**FAIL_SAFE,
                            "text": "REG Sec. 6 fail-safe (REDACTED_NAME B4.144 K1; REDACTED_NAME's values of 8 Nov 20:08Z, REG slots "
                                    "FS_BOX_AGE 1 h, FS_TOK_AGE 4 h 30 min, TOKSINCE_MAX_AGE 30 min): the run halts when the "
                                    "last good box-cost reading is older than box_age_s (counted from the launch with none, "
                                    "[internal cost accounting omitted]"
                                    "is older than tokens_age_s or missing (STALE shown past tokens_warn_s); the first launch "
                                    "and the go-halt need a file at most tokens_launch_s old; the keeper and the go-halt "
                                    "read these four values from here (REDACTED_NAME B4.150 K2); for the FINAL the generator checks "
                                    "the filled REG's three ages against them (B4.152 n1)"},
                 text="REG Sec. 6: with RUN_BOX = price x the run's box-h so far (the cost_END method), the run halts for a "
                      "[internal cost accounting omitted]"
                      "[internal cost accounting omitted]"
                      "inputs recomputed exactly (reg/cost_end_pilot.txt, reg/cost_end_s2.txt, reg/tokens_cmd2.txt; "
                      "[internal cost accounting omitted]"
                      "[internal cost accounting omitted]"
                      "(ops_v3/c104_keeper.sh) computes RUN_BOX at every tick and also halts for a report on the fail-safe "
                      "ages of halt.fail_safe (REG Sec. 6; a missing tokens file counts as stale)")
d["records"] = {"lean": "q, L, R, Rm, mband, type, seed, s, eng, flag, long, nres, reach, c0sha, t_pw, maxrss_mb (and "
                        "code_r2's rmax_w): cert_driver.py's lean record, FULL 0 for every chunk",
                "result_dir": "res_c104/c104_<type>_c<chunk:05d>.jsonl"}
d["data_handling"] = ("during the run the kit reads no record field outside the look program: the keeper's completion is a "
                      "line count, the stall-line events stay visible as operations, and the merge (c104_q/merge_c104.py) "
                      "parses records only to compare the copies of one chunk file, record by record on (seed, s) without "
                      "t_pw and maxrss_mb; the look program (c104_q/look_c104.py) prints decisions, never a count; after the "
                      "run the analysis program (c104_q/an_cert_c104.py) and the replays (c104_q/replay_q.py) read the "
                      "records (REG Sec. 7)")
d["programs"] = {"look": {"file": "c104_q/look_c104.py", "sha256": sha(f"{SNAP}/c104_q/look_c104.py")},
                 "merge": {"file": "c104_q/merge_c104.py", "sha256": sha(f"{SNAP}/c104_q/merge_c104.py")},
                 "analysis": {"file": "c104_q/an_cert_c104.py", "sha256": sha(f"{SNAP}/c104_q/an_cert_c104.py"),
                              "command": "python3 -I -B code_c104/c104_q/an_cert_c104.py prereg_c104/pw_s3_c104_FINAL.json "
                                         "MERGED --sums MERGED.SHA256SUMS --kit-log decisions.log",
                              "text": "REG Sec. 7 (REDACTED_NAME B4.144 A1): on REDACTED_NAME after the run's last merge; MERGED = the merge "
                                      "program's OUTDIR, decisions.log = the look program's decision log; exit 0 accepted, "
                                      "4 futility, 3 verification failure, 5 kit-log mismatch, 6 incomplete"},
                 "replay": {"file": "c104_q/replay_q.py", "sha256": sha(f"{SNAP}/c104_q/replay_q.py"),
                            "text": "REG Sec. 7: the bad samples replayed from seed on a second box and the full-record "
                                    "subset spot-checked, as at q = .103 (q = .103's c103_q/replay_q.py, byte for byte)"}}
d["launch_gates"] = gates
d["launch_gates_source"] = {"file": "reg/" + os.path.basename(GLIST), "sha256": sha(GLIST)}
d["template_check"] = {"file": TEMPLATE[0], "sha256": TEMPLATE[1], "names": tnames}
d["gate_kit"] = {"sha256sums": GATE_KIT, "sha256": sha(GATE_KIT)} if real else None
d["pins"] = {k: {"file": "pins/" + os.path.basename(p), "sha256": h} for k, (p, h) in PINS.items()}
d["pins"].update(tree_files=len(tree), tree_dir_name=os.path.basename(TREE))
d["fleet"] = {"boxes": FLEET, "text": "the existing stopped REDACTED_MACHINE_TYPE boxes (no new boxes); REDACTED_NAME's slot; halts "
                                      "and guard caps set at REDACTED_NAME's GO (ops/c104_go_halt.sh)"}
d["box_base"] = BB
d["canary_sha256"], d["canary_args"] = canary, CANARY_ARGS
d["canary_basis"] = ("v1_replay_r.py 0.102 8 15 15 16 60 777 directly and through vrun_r2.py T on each box at launch "
                     "(gate C-CAN); the q = .102 registration's shas (this snapshot's host00 outputs, asserted)")

# --- box files and the sha256 list
box = {p: [f"{SNAP}/{p}", f"{BB}/{p}"] for p in snap if not p.startswith(("kit/", "gatekit/"))}
box["coreh_guard_v2.py"] = [GUARD[0], f"{BB}/coreh_guard_v2.py"]
assert sha(GUARD[0]).startswith(GUARD[1])
for rel in pkg:
    box[f"prereg_c104/{rel}"] = [f"{PD}/{rel}", f"{BB}/prereg_c104/{rel}"]
d["box_files"] = box
files = {k: v[0] for k, v in box.items()}
files.update({f"prereg_c104/{rel}": src for rel, src in pkg.items()})   # their sha256 = the sources' (copied below)
files.update({f"kit/{f}": f"{SNAP}/kit/{f}" for f in KIT})
files.update({f"gatekit/{f}": f"{SNAP}/gatekit/{f}" for f in GATEKIT})
files.update({"canary/v1r_main.txt": f"{CAN}/v1r_main.txt", "canary/v1r2_main.txt": f"{CAN}/v1r2_main.txt",
              "canary/platform_r2_main.json": plat2_ref, "q102 FINAL": Q102[0]})
d["sha256"] = {k: sha(p) for k, p in files.items()}
d["sha256"].update({rel: sha(src) for rel, src in vfiles.items()})   # check_gates_v2: pre run gates by package path
d["freeze"] = ("prereg_c104/ots_freeze/SHA256SUMS lists this file, DESIGN_SHA256, the platform references, "
               "code_c104.SHA256SUMS, reg/, gates/ and pins/; it is OTS-stamped before the first chunk "
               "(c104_q/ots_check_c104.py at every launch); every package file and the dirs prereg_c104/, gates/, pins/ "
               "and reg/ are read-only from the generator on, ots_freeze/ from its stamp on")
d["drafted"] = now

# --- write the package; the gate check before DESIGN_SHA256 and the freeze list
os.makedirs(f"{PD}/ots_freeze", exist_ok=True)
for rel, src in pkg.items():
    os.makedirs(os.path.dirname(f"{PD}/{rel}") or PD, exist_ok=True)
    shutil.copyfile(src, f"{PD}/{rel}")
dout = f"{PD}/pw_s3_c104_FINAL.json"
with open(dout, "x") as f:
    json.dump(d, f, indent=1)
gc = subprocess.run([sys.executable, "-I", "-B", f"{SNAP}/c104_q/check_gates_v2.py", dout, PD, "--phase", "pre"],
                    capture_output=True, text=True)
print(gc.stdout.rstrip())
if gc.returncode != 0:
    os.rename(dout, dout + ".REFUSED")
    print(f"REFUSED: check_gates_v2 --phase pre rc={gc.returncode}; the FINAL is renamed {os.path.basename(dout)}.REFUSED, "
          "no DESIGN_SHA256 or freeze list written")
    sys.exit(8)
h = sha(dout)
with open(f"{PD}/DESIGN_SHA256", "x") as f:
    f.write(h + "\n")
listing = ["pw_s3_c104_FINAL.json", "DESIGN_SHA256"] + list(pkg)
with open(f"{PD}/ots_freeze/SHA256SUMS", "x") as f:
    for rel in listing:
        f.write(f"{sha(os.path.join(PD, rel))}  {rel}\n")
if test or syn:                                    # kit tests make no outward call: the TEST marker in place of a stamp
    with open(f"{PD}/ots_freeze/SHA256SUMS.ots", "x") as f:
        f.write(f"TEST-NOT-STAMPED {sha(PD + '/ots_freeze/SHA256SUMS')}\n")
for root, dirs, fs in os.walk(PD):
    for x in fs:
        os.chmod(os.path.join(root, x), 0o444)
if real:                                           # the package dirs read-only (ots_freeze/ after its stamp)
    for sub in ("gates", "pins", "reg"):
        os.chmod(f"{PD}/{sub}", 0o555)
    os.chmod(PD, 0o555)
print(f"{d['name']} written: q 0.104, L {L}, R {R}, n_max bulk {NMAX['bulk']:,} / edge {NMAX['edge']:,}, looks "
      f"bulk {lk_txt('bulk')} edge {lk_txt('edge')}, chunk {ch}, MemoryMax {mem}, NW {nw}, seed_base {base:,}; halt "
      f"worst ${d['halt']['worst_usd']:,} live >= ${d['halt']['live_threshold_usd']:,.0f}; gates {len(gates)} ({len(pre_run)} pre "
      f"run); freeze list {sha(PD + '/ots_freeze/SHA256SUMS')[:16]}; sha256 {h}"
      + ("" if not real else "; dirs prereg_c104/, gates/, pins/, reg/ read-only; ots_freeze/ read-only after its stamp"))
