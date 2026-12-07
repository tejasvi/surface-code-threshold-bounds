"""v6 = kit/gen_c105_final_v5.py (REDACTED_SHA) with the dealing-order programs of REDACTED_NAME's RULING REDACTED_SHA m5 rule (b) (REDACTED_NAME desk,
written by successor REDACTED_NAME): main_programs pin c105_q/look_c105_v2.py and c105_q/an_cert_c105_v2.py in place of
look_c105.py and an_cert_c105.py; "analysis" pins an_cert_c105_v2.py with its usage (--queue QUEUE_DIR, --go-halt
GOHALT_LOG); its REG_EPS must be filled; and HALT_JSON must carry "time_halt_h", a whole number of hours 4..120 (REDACTED_NAME's
ruling: launch + 100 h for c105; c105_go_halt_v5.sh refuses unless HALT_H equals it, and the keeper reads it every tick).
Nothing else changed. The text of v5 follows.
v5 = kit/gen_c105_final_v4.py (REDACTED_SHA) with the design JSON of kit/look_design_c105.py (REDACTED_NAME's GO; REDACTED_NAME: C-CPCERT
pins that JSON and the REG): c105 reads it at the registered path reg_inputs/LOOK_DESIGN_c105.json (TEST:
RUN/look_design.json); the REG manifest must list it (REG Sec. 10); its design fields must equal the FINAL's (q, L, R, Rm,
mband, types, chunk, frames, n, n_max, looks, eps_star, levels, alpha_type, alpha_look) and its decision_line the
decision output's DECISION line; it is copied into reg/ and recorded as "look_design": {file, sha256}. The rest is v4:
Generator of the q = .105 CERTIFICATE registration package, v4 (REDACTED_NAME desk, written by successor REDACTED_NAME; grown from
kit/gen_c105_final_v3.py REDACTED_SHA, the C2 generator). Kind "frames" (S1 side frames, REDACTED_NAME's joint driver
s1drv/s1drv.py) on the final engine pin tree_k10pin (REDACTED_NAME, REDACTED_LABEL: SHA256SUMS REDACTED_SHA, 87 files).
Sources; nobody types a design value:
- Rule v7's decision output DECIDE_OUT (the stdout of cert_rule_q105_v7_decide_v5.py REDACTED_SHA). Its last line is the
  binding "DECISION: L = <L>, bulk n = <nb>, edge n = <ne>, risk .., worst case $.., total $.. <= $14,000 (levels LV)";
  the line "  LV: L <L> (R <R>), bulk n <nb> (looks [..], c [..]), edge n <ne> (looks [..], c [..]); .." of the same level
  set gives the looks and c_j. Both are checked against REG_q105 Sec. 4 (TEMPLATE v4 REDACTED_SHA l.170-195): n_max = 160
  ceil(1.25 n / 160); looks n_max x 1/2, 3/4, 1, each a multiple of the chunk; c_j = kmax(n_j, eps*_t, 1e-9/3) as
  an_cert_c105.py computes it (the largest k with BinomCDF(k; n_j, eps*_t) <= 1e-9/3, -1 if none) at the level set's eps*
  (M3c: 3.62e-4 and 4.8 x 3.62e-4; M3c-off: 3.54e-4 and 4.5 x 3.54e-4, products in exact decimals); the union
  sum_j BinomCDF(c_j; n_j, eps*_t) <= 1e-9 per type.
- REG v4 constants (Sec. 1-6): q 0.105; R = Rm = 1.5L - 1, mband = R + 1; types bulk, L0, L1, L2, R0, R1, R2 (seed order);
  frame kinds bulk-only, L, R (i_k = 0, 1, 2); 40 draws per chunk (s = 0..39); seed = seed_base + 10^6 x i_k + chunk;
  chunks per kind: L and R = n_max(edge) / 40 (they cover the edges' n_max), bulk-only = n_max(bulk) / 40 (it covers the
  bulk's n_max without riders); K = 3; engine tag code_r2; the registered list in c / N_k, ties bulk-only, L, R.
- seed_base from the seed draw record SEED_RECORD (JSON key "seed_base"); the <P>-SEED verdict must name it: its line
  starts "PASS <P>-SEED ", holds " base=<seed_base> " and " chunks=<the three kinds' chunks summed> ", ends " disjoint".
- MemoryMax per frame kind from the <P>-S1-B2@<kind> verdicts (REG Sec. 8 row 13, C-G6 per job kind; the kind's line
  covers each job kind it can be dealt as): the line starts "PASS <P>-S1-B2 ", holds " kind=<kind> ", " L=<L> R=<R> " and
  " t_pw_s=<s> ", and ends " memorymax=<GiB>" (the form verify_box_c105.py reads).
- From the frozen C2 FINAL (prereg_c2, = its DESIGN_SHA256): the M4 box facts nw_per_box and cap_gb, the canary
  arguments, the box price and the watchdog base. WATCHDOG: each C2 limit x r, rounded up to 100 s and never below C2's,
  r = the largest t_pw_s of the three <P>-S1-B2 lines / the t_pw_s of C2's frozen C2-G6@bulk verdict (gates_c2).
- The fleet from FLEET_FILE ("NAME ZONE" lines: the boxes that exist at the freeze): fleet = {"boxes": [..], "zones":
  {name: zone}}. There is no single "zone": the C2 go-halt (v2) reads one zone and refuses this FINAL; the certificate's
  go-halt must read the zone per box.
- HALT_JSON (REDACTED_NAME's halt values, as in v3); GATE_LIST (REDACTED_NAME's launch_gates_q105.json from REG Sec. 8); PLATDIR (the
  final pin's M4 platform references, MG-2: platform_ref.json, platform_r2_ref.json, canary_sha256.json); KIT_MANIFEST
  (the certificate kit's manifest, with its .ots); REG_MANIFEST (the REG's freeze manifest, with its .ots): it lists, each
  at its sha256, the filled REG text (one REG_q105_v<N>.md, which must quote the DECISION line verbatim and say
  "seed_base = <seed_base>") and DECIDE_OUT (Sec. 10). <P>-FREEZE must name both manifests: " reg_manifest=<sha8> " and
  " kit_manifest=<sha8> ".
Driver fields: "driver" = thr_driver.py, the K-thread stage 1 that s1drv installs as thr_driver does (the frozen launcher
and verify_box_c105.py accept only thr_driver.py or cert_driver.py, and the launcher checks thr_driver.py and r2thr.py on
the box); "frame_driver" names s1drv/s1drv.py and its replay entry s1drv/s1replay.py, which are snapshot box files at
their sha256 like every other; make_c105_jobs.py writes s1drv/s1drv.py into every frames line.
The snapshot code_c105/ (built once by --snapshot, before the kit manifest): the pin tree's files byte-identical, the
runner c105_q/, the guard and s1drv/ (s1drv.py, s3pj.py, s1replay.py). main_programs: make_c105_jobs, assign_c105,
look_c105, merge_c105 and an_cert_c105 (the keeper checks them every tick); "analysis" pins an_cert_c105.py with its
usage. For c105 its REG_EPS must be filled (no "REG_EPS = None" line).
The package, as v3: the FINAL, DESIGN_SHA256, pins/, the platform references, gates/ (the pre-freeze run-scope verdicts),
reg/ (the decision output, the seed record, the gate list, the halt values, the fleet file; for c105 also both manifests
with their proofs) and ots_freeze/SHA256SUMS, to be OTS-stamped before the first chunk. check_gates_v2.py FINAL PD
--phase pre must pass; otherwise the FINAL is renamed .REFUSED and no freeze list is written.
usage:
  python -I -B gen_c105_final_v4.py c105 --snapshot
  python -I -B gen_c105_final_v4.py c105 --candidate DECIDE_OUT SEED_RECORD REG_MANIFEST GATE_LIST PLATDIR KIT_MANIFEST FLEET_FILE HALT_JSON
  python -I -B gen_c105_final_v4.py c105 --checked TEXT DECIDE_OUT SEED_RECORD REG_MANIFEST GATE_LIST PLATDIR KIT_MANIFEST FLEET_FILE HALT_JSON
  python -I -B gen_c105_final_v4.py t105 --test RUN    (TEST registration, gate prefix T; RUN holds decide.txt,
      seed_record.json, reg/REG_MANIFEST.txt, gates/launch_gates_TEST.json and its verdicts, platform/, canary/,
      fleet.txt and halt_test.json; the snapshot is built in RUN)"""
import json, hashlib, datetime, sys, os, re, math, shutil, subprocess
from decimal import Decimal
from fractions import Fraction
from scipy.stats import binom

SUB = "REDACTED_PATH"
MB = f"{SUB}/REDACTED_NAME/cert105"
KITD = os.path.dirname(os.path.abspath(__file__))
SELF = os.path.abspath(__file__)
PIN = f"{SUB}/REDACTED_NAME/A/REDACTED_NAME_REDACTED_LABEL/pin_k10"
TREE, TREE_SUMS = f"{PIN}/tree_k10pin", "REDACTED_SHA"            # REDACTED_NAME's final pin (A4_PIN_k10_v1.md), REDACTED_NAME's brief
PIN_RECS = {"freeze": f"{PIN}/tree_k10pin.FREEZE.txt", "pin_record": f"{PIN}/A4_PIN_k10_v1.md",
            "build": f"{TREE}/BUILD_libskew_selinv_k10.txt"}
S1D, S1FILES = f"{MB}/s1drv", ["s1drv.py", "s3pj.py", "s1replay.py"]
RUNNER = ["make_c105_jobs.py", "sched_c105.py", "c105_launch.sh", "box_gates_c105.py", "verify_box_c105.py",
          "check_gates_v2.py", "ots_check_c105.py", "sync_to_box_c105.sh", "assign_c105.py"]
MAIN_PROGRAMS = ["make_c105_jobs.py", "assign_c105.py", "look_c105_v2.py", "merge_c105.py", "an_cert_c105_v2.py"]
GUARD = ("REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py", "c2217ca1")
C2PD = f"{MB}/prereg_c2"
C2_G6_BULK = f"{MB}/gates_c2/C2-G6@bulk.txt"
TYPES7 = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
EDGES, KINDS = TYPES7[1:], ["bulk", "L", "R"]
Q, CHUNK, STEP, K, ENG, A_TYPE, A_LOOK = 0.105, 40, 1_000_000, 3, "code_r2", 1e-9, 1e-9 / 3
LEVELS = {"M3c": ("3.62e-4", "4.8"), "M3c-off": ("3.54e-4", "4.5")}   # REG Sec. 0: bulk level, edge factor
PLAT_FILES = ["platform_ref.json", "platform_r2_ref.json", "canary_sha256.json"]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
stamp = now.replace("-", "").replace(":", "")


def kmax(n, eps, alpha):                                       # an_cert_c105.py's kmax, verbatim
    la, k = math.log(alpha), -1
    while k + 1 <= n and binom.logcdf(k + 1, n, eps) <= la:
        k += 1
    return k


def nmax(n):                                                   # REG Sec. 4: n_max = 160 ceil(1.25 n / 160)
    return 160 * math.ceil(Fraction(5 * n, 4) / 160)


def ints(s):
    return [int(x) for x in s.split(",")]


def parse_decide(p):
    """the binding DECISION line (the last non-blank line) and the level line of its level set"""
    lines = [l.rstrip("\n") for l in open(p)]
    nb = [l for l in lines if l.strip()]
    m = re.fullmatch(r"DECISION: L = (\d+), bulk n = (\d+), edge n = (\d+), risk ([0-9.]+), worst case \$([0-9,]+), "
                     r"total \$([0-9,]+) <= \$14,000 \(levels (M3c|M3c-off)\)", nb[-1] if nb else "")
    assert m, ("the decision output's last line is not a binding DECISION", nb[-1:] or "empty")
    assert sum(l.startswith("DECISION:") for l in nb) == 1, "more than one unprefixed DECISION line"
    assert sum(l.startswith("(recorded, not binding) DECISION") for l in nb) == 1, "no recorded line of the other levels"
    L, n_b, n_e, lv = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(7)
    lvl = [l for l in lines if l.startswith(f"  {lv}: L ")]
    assert len(lvl) == 1, ("one level line of", lv, len(lvl))
    m2 = re.match(rf"  {re.escape(lv)}: L (\d+) \(R (\d+)\), bulk n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\), "
                  rf"edge n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\); ", lvl[0])
    assert m2, ("the level line's form", lvl[0][:160])
    assert (int(m2.group(1)), int(m2.group(3)), int(m2.group(6))) == (L, n_b, n_e), "the level line is not the DECISION's"
    assert 2 * int(m2.group(2)) == 3 * L - 2, "R is not 1.5L - 1"
    return dict(L=L, R=int(m2.group(2)), n_bulk=n_b, n_edge=n_e, levels=lv, line=nb[-1], level_line=lvl[0],
                looks={"bulk": ints(m2.group(4)), "edge": ints(m2.group(7))},
                c={"bulk": ints(m2.group(5)), "edge": ints(m2.group(8))})


def manifest(p):
    """a sha256sum-form manifest of absolute paths: {path: sha}; every file still at its sha256"""
    km = {}
    for l in open(p):
        if l.strip():
            h, q = l.rstrip("\n").split(None, 1)
            km[q.lstrip("*")] = h
    moved = [q for q, h in km.items() if not os.path.isfile(q) or sha(q) != h]
    assert not moved, ("manifest files moved since the freeze", p, moved[:5])
    return km


def gate_line(gates, name, GD):
    g = [x for x in gates if x["name"] == name and x["scope"] == "run" and x["phase"] == "pre"]
    assert len(g) == 1, ("one pre-freeze run-scope gate named", name)
    with open(f"{GD}/{os.path.basename(g[0]['file'])}") as f:
        return f.readline().rstrip("\n"), g[0]["file"]


argv = sys.argv[1:]
regn, mode = (argv + ["", ""])[:2]
assert (regn == "t105" and mode == "--test" and len(argv) == 3) or \
       (regn == "c105" and ((mode == "--snapshot" and len(argv) == 2) or (mode == "--candidate" and len(argv) == 10)
                            or (mode == "--checked" and len(argv) == 11))), sys.argv
test = mode == "--test"
assert sha(TREE + ".SHA256SUMS").startswith(TREE_SUMS), "the final pin's manifest"
assert sha(GUARD[0]).startswith(GUARD[1]), "the core-h guard"
C2F = json.load(open(f"{C2PD}/pw_s3_c2_FINAL.json"))
assert sha(f"{C2PD}/pw_s3_c2_FINAL.json") == open(f"{C2PD}/DESIGN_SHA256").read().strip(), "the C2 FINAL is not frozen"
if test:
    RUN = os.path.abspath(argv[2])
    SNAP, PD, BB, GD, P = f"{RUN}/code_t105", f"{RUN}/W/prereg_t105", f"{RUN}/W", f"{RUN}/gates", "T"
    DEC, SREC, RMAN, GLIST = f"{RUN}/decide.txt", f"{RUN}/seed_record.json", f"{RUN}/reg/REG_MANIFEST.txt", \
        f"{GD}/launch_gates_TEST.json"
    PLAT = (f"{RUN}/platform/platform_ref.json", f"{RUN}/platform/platform_r2_ref.json", f"{RUN}/canary/canary_sha256.json")
    FLEETF, HALTJ, KMAN, NAME = f"{RUN}/fleet.txt", f"{RUN}/halt_test.json", None, "TEST-NOT-A-REGISTRATION"
    LOOKD = f"{RUN}/look_design.json"
else:
    SNAP, BB, GD, P, NAME = f"{MB}/code_c105", "REDACTED_PATH/c105", f"{MB}/gates_c105", "C", "pw_s3_c105_FINAL"
    if mode != "--snapshot":
        DEC, SREC, RMAN, GLIST, PLATD, KMAN, FLEETF, HALTJ = (os.path.abspath(x) for x in argv[-8:])
        PD = f"{MB}/prereg_c105_candidate_{stamp}" if mode == "--candidate" else f"{MB}/prereg_c105"
        PLAT = tuple(f"{PLATD}/{n}" for n in PLAT_FILES)
        LOOKD = f"{MB}/reg_inputs/LOOK_DESIGN_c105.json"   # the registered path

# --- the snapshot: the pin tree's files byte-identical, the runner c105_q/, the guard and s1drv/ (built once)
tree = {}
for l in open(TREE + ".SHA256SUMS"):
    if l.strip():
        h, p = l.split()
        tree[p[2:] if p.startswith("./") else p] = h
own = {f"c105_q/{f}": sha(f"{KITD}/c105_q/{f}") for f in RUNNER}
own.update({f"s1drv/{f}": sha(f"{S1D}/{f}") for f in S1FILES})
own["coreh_guard_v2.py"] = sha(GUARD[0])
assert not set(own) & set(tree), ("the pin tree holds kit files of its own", sorted(set(own) & set(tree)))
if not os.path.exists(SNAP):
    assert test or mode == "--snapshot", "code_c105/ is made by --snapshot before the kit manifest, never here"
    for p in tree:
        os.makedirs(os.path.dirname(f"{SNAP}/{p}") or SNAP, exist_ok=True)
        shutil.copy2(f"{TREE}/{p}", f"{SNAP}/{p}")
    os.makedirs(f"{SNAP}/c105_q")
    os.makedirs(f"{SNAP}/s1drv")
    for f in RUNNER:
        shutil.copy2(f"{KITD}/c105_q/{f}", f"{SNAP}/c105_q/{f}")
    for f in S1FILES:
        shutil.copy2(f"{S1D}/{f}", f"{SNAP}/s1drv/{f}")
    shutil.copy2(GUARD[0], f"{SNAP}/coreh_guard_v2.py")
    with open(f"{SNAP}/SHA256SUMS", "x") as f:
        for p in sorted(tree) + sorted(own):
            f.write(f"{sha(f'{SNAP}/{p}')}  {p}\n")
snap = {}
for l in open(f"{SNAP}/SHA256SUMS"):
    if l.strip():
        h, p = l.split()
        snap[p] = h
assert set(snap) == set(tree) | set(own), "the snapshot holds other files"
for p, h in list(tree.items()) + list(own.items()):
    assert snap[p] == h and sha(f"{SNAP}/{p}") == h, ("snapshot file differs from its source", p)
assert {"thr_driver.py", "r2thr.py", "cert_driver.py"} <= set(tree), "the pin tree lacks the K-thread driver files"
if mode == "--snapshot":
    print(f"c105: snapshot {SNAP}: {len(snap)} files, SHA256SUMS sha256 {sha(f'{SNAP}/SHA256SUMS')}")
    sys.exit(0)
main_programs = {f"c105_q/{f}": sha(f"{KITD}/c105_q/{f}") for f in MAIN_PROGRAMS}
assert all(main_programs[k] == snap[k] for k in main_programs if k in snap), "a main-side copy differs from the snapshot's"
if not test:
    assert "\nREG_EPS = None" not in open(f"{KITD}/c105_q/an_cert_c105_v2.py").read(), "an_cert_c105_v2.py: REG_EPS not filled"

# --- the design from the decision output, checked against REG Sec. 4
dz = parse_decide(DEC)
L, R, lv = dz["L"], dz["R"], dz["levels"]
eb, kap = (Decimal(x) for x in LEVELS[lv])
eps = dict({"bulk": float(eb)}, **{t: float(kap * eb) for t in EDGES})
n_of = dict({"bulk": dz["n_bulk"]}, **{t: dz["n_edge"] for t in EDGES})
looks, n_max = {}, {}
for grp, t0 in (("bulk", "bulk"), ("edge", "L0")):
    nm = nmax(n_of[t0])
    want = [nm // 2, 3 * nm // 4, nm]
    assert dz["looks"][grp] == want, (f"{grp} looks are not n_max x 1/2, 3/4, 1", dz["looks"][grp], want)
    assert all(x % CHUNK == 0 for x in want), (f"{grp} looks are not whole chunks", want)
    cs = [kmax(n, eps[t0], A_LOOK) for n in want]
    assert dz["c"][grp] == cs, (f"{grp} c_j are not kmax(n_j, eps*, 1e-9/3)", dz["c"][grp], cs)
    union = sum(float(binom.cdf(c, n, eps[t0])) for c, n in zip(cs, want))
    assert union <= A_TYPE, (f"{grp} union", union)
    for t in (["bulk"] if grp == "bulk" else EDGES):
        n_max[t] = nm
        looks[t] = [{"j": j + 1, "n": n, "chunks": n // CHUNK, "c": c} for j, (n, c) in enumerate(zip(want, cs))]
frames = {"bulk": n_max["bulk"] // CHUNK, "L": n_max["L0"] // CHUNK, "R": n_max["L0"] // CHUNK}
assert max(frames.values()) <= STEP, "a chunk index reaches the seed step"
LD = json.load(open(LOOKD))                                 # v5: the C-LOOKTEST / C-CPCERT design JSON
for k_, v_ in dict(q=Q, L=L, R=R, Rm=R, mband=R + 1, types=TYPES7, chunk=CHUNK, frames=frames, n=n_of, n_max=n_max, looks=looks,
                   eps_star=eps, levels=lv, alpha_type=A_TYPE, alpha_look=A_LOOK, decision_line=dz["line"]).items():
    assert LD.get(k_) == v_, ("the look design differs from the FINAL's design", k_)

# --- seed, fleet, halt
SR = json.load(open(SREC))
SB = SR["seed_base"]
assert type(SB) is int and SB > 0, ("seed_base", SB)
gates = json.load(open(GLIST))
sl, sfile = gate_line(gates, f"{P}-SEED", GD)
assert sl.startswith(f"PASS {P}-SEED ") and f" base={SB} " in sl and f" chunks={sum(frames.values())} " in sl \
    and sl.endswith(" disjoint"), ("the seed verdict is not this FINAL's block", sl)
fleet, zones = [], {}
for l in open(FLEETF):
    if l.strip() and not l.startswith("#"):
        n, z = l.split()
        assert re.fullmatch(r"test-box-\d" if test else r"qec-m4-\d\d", n) and re.fullmatch(r"REDACTED_REGION-[abc]", z), (n, z)
        assert n not in zones, ("fleet name twice", n)
        fleet.append(n)
        zones[n] = z
assert 1 <= len(fleet) <= 20, ("fleet of 1..20 boxes", len(fleet))
HV = json.load(open(HALTJ))
FS = HV.get("fail_safe") or {}
assert all(type(FS.get(k)) is int and FS[k] > 0 for k in ("box_age_s", "tokens_warn_s", "tokens_age_s", "tokens_launch_s")), \
    ("halt.fail_safe: four positive integer ages", FS)
for k in ("[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]"):
    assert type(HV.get(k)) in (int, float) and HV[k] >= 0, ("halt value", k, HV.get(k))
assert HV.get("price") == C2F["halt"]["price"], ("the halt price is not the M4 box price", HV.get("price"))
assert type(HV.get("time_halt_h")) is int and 4 <= HV["time_halt_h"] <= 120, ("halt.time_halt_h: whole hours 4..120", HV.get("time_halt_h"))
assert test or HV["live_threshold_usd"] <= 14000, "the live threshold exceeds the item's $14,000 cap"

# --- MemoryMax per frame kind and the watchdog from the B2 verdicts
mem, memg, tpw = {}, {}, {}
for k in KINDS:
    line, gf = gate_line(gates, f"{P}-S1-B2@{k}", GD)
    mt = re.search(r" t_pw_s=(\d+(?:\.\d+)?) ", line)
    mm = re.search(r" memorymax=(\d+)$", line)
    assert line.startswith(f"PASS {P}-S1-B2 ") and f" kind={k} " in line and f" L={L} R={R} " in line and mt and mm, line
    mem[k], memg[k], tpw[k] = int(mm.group(1)), gf, float(mt.group(1))
    assert 1 <= mem[k] <= int(C2F["cap_gb"]), ("MemoryMax out of 1..cap_gb", k, mem[k])
c2t = re.search(r" t_pw_s=(\d+(?:\.\d+)?) ", open(C2_G6_BULK).readline())
assert c2t, "C2's frozen C2-G6@bulk verdict holds no t_pw_s"
r = max(tpw.values()) / float(c2t.group(1))
wd = {k: max(int(v), 100 * math.ceil(int(v) * r / 100)) for k, v in C2F["watchdog"].items()}

# --- c105: the REG manifest (the filled REG and the decision output), the kit manifest, the freeze verdict
if test:
    reg_text = [p for p in (f"{RUN}/reg/{x}" for x in sorted(os.listdir(f"{RUN}/reg"))) if re.search(r"REG_q105_v\w+\.md$", p)]
else:
    for p in (RMAN, RMAN + ".ots", KMAN, KMAN + ".ots"):
        assert os.path.isfile(p), ("missing", p)
    rm = manifest(RMAN)
    assert DEC in rm, "the REG manifest does not list the decision output (REG Sec. 10)"
    assert LOOKD in rm, "the REG manifest does not list the look design (REG Sec. 10)"
    reg_text = [p for p in rm if re.search(r"/REG_q105_v\d+\.md$", p)]
    km = manifest(KMAN)
    for p in [f"{SNAP}/SHA256SUMS", SELF] + list(PLAT) + [f"{KITD}/c105_q/{f}" for f in MAIN_PROGRAMS]:
        assert p in km, ("the kit manifest does not list", p)
    fz, _ = gate_line(gates, f"{P}-FREEZE", GD)
    assert fz.startswith(f"PASS {P}-FREEZE ") and f" reg_manifest={sha(RMAN)[:8]} " in fz + " " \
        and f" kit_manifest={sha(KMAN)[:8]} " in fz + " ", ("the freeze verdict does not name both manifests", fz)
assert len(reg_text) == 1, ("one filled REG text", reg_text)
rt = open(reg_text[0]).read()
assert dz["line"] in rt and f"seed_base = {SB}" in rt, "the REG text does not quote the DECISION line and seed_base"
assert not os.path.exists(f"{PD}/pw_s3_{regn}_FINAL.json"), "a registration already exists in " + PD

# --- the package
pre_run = [g for g in gates if g["scope"] == "run" and g["phase"] == "pre"]
for d_ in ("gates", "pins", "reg"):
    os.makedirs(f"{PD}/{d_}", exist_ok=True)
for g in pre_run:
    shutil.copy2(f"{GD}/{os.path.basename(g['file'])}", f"{PD}/{g['file']}")
shutil.copy2(TREE + ".SHA256SUMS", f"{PD}/pins/tree.SHA256SUMS")
for k, p in PIN_RECS.items():
    shutil.copy2(p, f"{PD}/pins/{os.path.basename(p)}")
shutil.copy2(PLAT[0], f"{PD}/platform_ref.json")
shutil.copy2(PLAT[1], f"{PD}/platform_r2_ref.json")
CAN = json.load(open(PLAT[2]))
REGF = [DEC, SREC, GLIST, HALTJ, FLEETF, LOOKD] + ([] if test else [RMAN, RMAN + ".ots", KMAN, KMAN + ".ots"])
assert len({os.path.basename(p) for p in REGF}) == len(REGF), "two reg/ inputs share a file name"
for p in REGF:
    shutil.copy2(p, f"{PD}/reg/{os.path.basename(p)}")
rf = lambda p: {"file": f"reg/{os.path.basename(p)}", "sha256": sha(p)}  # noqa: E731
box_files = {p: [f"{SNAP}/{p}", f"{BB}/{p}"] for p in sorted(snap)}
fin = dict(
    name=NAME, status=("TEST registration" if test else "q = .105 certificate registration (frames, tree_k10pin, M4)"),
    drafted=now, kind="frames", q=Q, L=L, R=R, Rm=R, mband=R + 1, types=TYPES7, frames=frames, chunk=CHUNK,
    n=n_of, n_max=n_max, looks=looks, eps_star=eps, levels=lv, alpha_type=A_TYPE, alpha_look=A_LOOK,
    decision=dict(rf(DEC), line=dz["line"], level_line=dz["level_line"]),
    threads=K, driver="thr_driver.py", frame_driver={"file": "s1drv/s1drv.py", "replay": "s1drv/s1replay.py"},
    engine=ENG, file_prefix="t105" if test else "c105", seed_base=SB, seed_step_type=STEP,
    seed_rule=f"seed = {SB} + {STEP} x i_k + chunk, i_k = 0, 1, 2 for the frame kinds bulk-only, L, R; chunk = 0 .. N_k - 1",
    seed_record=rf(SREC), look_design=rf(LOOKD),
    memory_max_gb=mem, memory_gates=memg, nw_per_box=int(C2F["nw_per_box"]), cap_gb=int(C2F["cap_gb"]), watchdog=wd,
    watchdog_rule=f"C2's limits x r = {r:.4f} (largest {P}-S1-B2 t_pw_s {max(tpw.values())} / C2-G6@bulk t_pw_s "
                  f"{c2t.group(1)}), rounded up to 100 s, never below C2's",
    canary_args=C2F["canary_args"], canary_sha256=CAN, platform_refs={"base": "platform_ref.json", "r2": "platform_r2_ref.json"},
    gate_prefix=P, launch_gates=gates, launch_gates_source=rf(GLIST),
    pins={"tree_manifest": {"file": "pins/tree.SHA256SUMS", "sha256": sha(TREE + ".SHA256SUMS")},
          "records": {k: {"file": f"pins/{os.path.basename(p)}", "sha256": sha(p)} for k, p in PIN_RECS.items()},
          "tree_files": len(tree)},
    engine_tree={"dir": TREE, "manifest_sha256": sha(TREE + ".SHA256SUMS")},
    fleet={"boxes": fleet, "zones": zones, "source": rf(FLEETF)}, box_base=BB,
    halt=dict(HV, source=rf(HALTJ)),
    launch_order="increasing chunk / N_k as exact fractions, ties bulk-only, L, R (REG_q105 Sec. 6); each line carries "
                 "its kind's full target list; the fleet queue deals it in that order with the hold-back of Sec. 6 "
                 "(c105_q/look_c105_v2.py, c105_q/assign_c105.py frames mode); the bulk order is the dealing ledger's "
                 "(queue/assigned.txt; REDACTED_NAME's rule (b))",
    main_programs=main_programs,
    analysis={"program": "c105_q/an_cert_c105_v2.py", "sha256": main_programs["c105_q/an_cert_c105_v2.py"],
              "usage": "an_cert_c105_v2.py FINAL.json RESDIR --queue QUEUE_DIR --sums SUMS --kit-log DECISIONS.log --go-halt GOHALT_LOG"},
    generator={"file": SELF, "sha256": sha(SELF)}, box_files=box_files,
    sha256=dict({p: snap[p] for p in snap}, **{g["file"]: sha(f"{PD}/{g['file']}") for g in pre_run}))
if test:
    fin["test_thresholds"] = True
else:
    fin["reg_manifest"] = dict(rf(RMAN), ots=f"reg/{os.path.basename(RMAN)}.ots", reg_text=reg_text[0])
    fin["kit_manifest"] = dict(rf(KMAN), ots=f"reg/{os.path.basename(KMAN)}.ots")
    if mode == "--checked":
        fin["candidate_check"] = argv[2]
fp = f"{PD}/pw_s3_{regn}_FINAL.json"
with open(fp, "x") as f:
    json.dump(fin, f, indent=1)
r_ = subprocess.run([sys.executable, "-I", "-B", f"{KITD}/c105_q/check_gates_v2.py", fp, PD, "--phase", "pre"],
                    capture_output=True, text=True)
print(r_.stdout.strip().splitlines()[-1] if r_.stdout.strip() else r_.stderr[-300:])
if r_.returncode != 0:
    os.replace(fp, fp + ".REFUSED")
    sys.exit("check_gates_v2 --phase pre FAILED: the FINAL is renamed .REFUSED; no freeze list written")
with open(f"{PD}/DESIGN_SHA256", "x") as f:
    f.write(sha(fp) + "\n")
os.makedirs(f"{PD}/ots_freeze", exist_ok=True)
files = []
for root, _, fs in os.walk(PD):
    for fn in fs:
        rel = os.path.relpath(os.path.join(root, fn), PD)
        if not rel.startswith("ots_freeze/") and not rel.startswith("gates_box/"):
            files.append(rel)
with open(f"{PD}/ots_freeze/SHA256SUMS", "x") as f:
    for rel in sorted(files):
        f.write(f"{sha(f'{PD}/{rel}')}  {rel}\n")
print(f"{regn}: FINAL {fp} sha256 {sha(fp)[:16]}; L {L} R {R} levels {lv}; frames {frames}; seed_base {SB}; "
      f"{len(fleet)} boxes; {len(box_files)} box files; {len(files)} package files in ots_freeze/SHA256SUMS "
      f"({sha(f'{PD}/ots_freeze/SHA256SUMS')[:16]}): stamp it before the first chunk")
