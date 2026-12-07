"""Generator of a q = .105 kit registration package, v3 (REDACTED_NAME, REDACTED_NAME/cert105; v2 with REDACTED_NAME's B4.180 s1 and s3 and
REDACTED_NAME's REVIEW_C2KIT_REDACTED_NAME_v1 F3: c2's watchdog sample and rerun limits scaled by about 2.5 with the bulk t_pw (8,900 and
6,700 s; the 86,400 s job backstop kept); the C2-SEED verdict must name the block, the formula and the chunk count that
the FINAL's own seed_base, seed_step_type and chunks give; the gate list must hold C2-G6-SESSION).
v2: kit/gen_c105_final.py REDACTED_SHA with the
design, the gate list, the platform references and the kit manifest as arguments, after REDACTED_NAME's DESIGN_C2_q105 v1).
It makes the snapshot code tree for the boxes (the pinned engine tree's files byte-identical plus the runner c105_q/ and
the guard), the FINAL JSON pw_s3_<REGN>_FINAL.json and its freeze package in PD.
- REGN c2: the characterization C2 of GO_q105_v1 on the k8f tree (REDACTED_NAME's word of 2026-11-26T07:33Z), single-type frames,
  REDACTED_NAME's C2 design: q 0.105, (L, R) = (594, 890), bulk 3,000 chunks and 250 per edge type of 40 samples, seeds
  9,950,000,000 + 1,000,000 x type index + chunk, files c105_<type>_L594_R890_c<chunk:04d>.jsonl, K = 3, on the M4 fleet.
  Steps: (1) --snapshot builds code_c2/ once; (2) ops/make_kit_manifest_c2.py lists it with the main-side programs (this
  file among them) and the M4 platform references, and the list is OTS-stamped; (3) the run-scope gates are made into
  gates_c2/ (C2-FREEZE on the stamped manifest); (4) --candidate, then --checked after the review, build the package.
  In (4) every file of the kit manifest must still be at its sha256, the manifest must list code_c2/SHA256SUMS, this
  generator and the three platform files given, and the C2-FREEZE line must name the manifest's and the design's sha8.
- REGN t105: a TEST registration for the local end-to-end test (kit/test_c105_local_v2.sh): tiny sizes on the same
  engine; the snapshot is built in the test's own run folder.
Package contents: the FINAL (every field the kit reads; main_programs = the sha256 of the main-side programs the keeper
and the merge run, which the keeper checks before each tick), DESIGN_SHA256, pins/ (the tree manifest and its records),
the platform references, gates/ (the pre-freeze run-scope verdict files, copied from GD), reg/ (c2: REDACTED_NAME's design, the
gate list, the kit manifest and its OTS proof; t105: the gate list), and ots_freeze/SHA256SUMS over all of them, to be
OTS-stamped before the first chunk. check_gates_v2.py FINAL PD --phase pre must pass, otherwise the FINAL is renamed
.REFUSED and no freeze list is written.
usage:
  python -I -B gen_c105_final_v3.py c2 --snapshot
  python -I -B gen_c105_final_v3.py c2 --candidate DESIGN_MD GATE_LIST PLATDIR KIT_MANIFEST FLEET_N HALT_JSON
  python -I -B gen_c105_final_v3.py c2 --checked TEXT DESIGN_MD GATE_LIST PLATDIR KIT_MANIFEST FLEET_N HALT_JSON
  python -I -B gen_c105_final_v3.py t105 --test RUN      (RUN holds gates/, canary/, platform/ and halt_test.json)
FLEET_N: the fleet is node01 .. qec-m4-<FLEET_N> (1..20), the boxes that exist at the freeze. HALT_JSON: the run halt's
values (REG_q104 Sec. 6 as REDACTED_NAME's C2 design keeps it), written by REDACTED_NAME or from REDACTED_NAME's and REDACTED_NAME's numbers, never typed
[internal cost accounting omitted]
[internal cost accounting omitted]
reg/ and its values to the FINAL's "halt", which the keeper and the go-halt read."""
import json, hashlib, datetime, sys, os, shutil, subprocess

SUB = "REDACTED_PATH"
MB = f"{SUB}/REDACTED_NAME/cert105"
KITD = os.path.dirname(os.path.abspath(__file__))
SELF = os.path.abspath(__file__)
TREE = f"{SUB}/REDACTED_NAME/kopt/k8/tree_selinv_k8f"
TREE_SUMS = "REDACTED_SHA"                                       # sha256 first 8 of the k8f manifest (REDACTED_NAME, REDACTED_NAME's word)
BUILD_REC = f"{SUB}/REDACTED_NAME/kopt/k8/BUILD_libskew_selinv.txt"
RUNNER = ["make_c105_jobs.py", "sched_c105.py", "c105_launch.sh", "box_gates_c105.py", "verify_box_c105.py",
          "check_gates_v2.py", "ots_check_c105.py", "sync_to_box_c105.sh", "assign_c105.py"]
MAIN_PROGRAMS = ["make_c105_jobs.py", "assign_c105.py", "merge_c105.py"]   # run on REDACTED_NAME from the keeper's kit folder
GUARD = ("REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py", "c2217ca1")
TYPES7 = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
FLEET = [f"node{i:02d}" for i in range(1, 21)]
CANARY_ARGS = ["0.102", "8", "15", "15", "16", "60", "777"]
PLAT_FILES = ["platform_ref.json", "platform_r2_ref.json", "canary_sha256.json"]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
stamp = now.replace("-", "").replace(":", "")

argv = sys.argv[1:]
regn, mode = (argv + ["", ""])[:2]
assert (regn == "t105" and mode == "--test" and len(argv) == 3) or \
       (regn == "c2" and ((mode == "--snapshot" and len(argv) == 2) or (mode == "--candidate" and len(argv) == 8)
                          or (mode == "--checked" and len(argv) == 9))), sys.argv
test = mode == "--test"
assert sha(TREE + ".SHA256SUMS").startswith(TREE_SUMS), "the k8f manifest"
assert sha(GUARD[0]).startswith(GUARD[1]), "the core-h guard"
if test:
    RUN = os.path.abspath(argv[2])
    SNAP, PD, BB, GD = f"{RUN}/code_t105", f"{RUN}/W/prereg_t105", f"{RUN}/W", f"{RUN}/gates"
    D = dict(name="TEST-NOT-A-REGISTRATION", q=0.105, L=8, R=11, types=["bulk", "L0", "R0"],
             chunks={"bulk": 6, "L0": 2, "R0": 2}, chunk=3, seed_base=9_797_600_000, seed_step_type=10_000,
             nw=4, cap=16, watchdog=dict(job_maxsec=3600, sample_maxsec=600, rerun_maxsec=120), fleet=["test-box-0"],
             zone="REDACTED_ZONE", prefix="t105", price=2.329)
    PLATD = f"{RUN}/platform"
    PLAT = (f"{PLATD}/platform_ref.json", f"{PLATD}/platform_r2_ref.json", f"{RUN}/canary/canary_sha256.json")
    GLIST = f"{GD}/launch_gates_TEST.json"
    HALTJ = f"{RUN}/halt_test.json"
else:
    SNAP = f"{MB}/code_c2"
    BB, GD = "REDACTED_PATH/c2", f"{MB}/gates_c2"
    D = dict(name="pw_s3_c2_FINAL", q=0.105, L=594, R=890, types=TYPES7,
             chunks=dict({"bulk": 3000}, **{t: 250 for t in TYPES7[1:]}), chunk=40, seed_base=9_950_000_000,
             seed_step_type=1_000_000, nw=37, cap=2600, watchdog=dict(job_maxsec=86400, sample_maxsec=8900, rerun_maxsec=6700),
             fleet=FLEET, zone="REDACTED_ZONE", prefix="c105", price=2.329)
    if mode != "--snapshot":
        DESIGN, GLIST, PLATD, KMAN = (os.path.abspath(x) for x in argv[-6:-2])
        NFLEET, HALTJ = int(argv[-2]), os.path.abspath(argv[-1])
        assert 1 <= NFLEET <= 20, ("FLEET_N 1..20", NFLEET)
        D["fleet"] = FLEET[:NFLEET]
        PD = f"{MB}/prereg_c2_candidate_{stamp}" if mode == "--candidate" else f"{MB}/prereg_c2"
        PLAT = tuple(f"{PLATD}/{n}" for n in PLAT_FILES)
L, R = D["L"], D["R"]
assert 2 * R == 3 * L - 2

# --- the snapshot: the tree's files byte-identical, the runner c105_q/ and the guard, nothing else (built once)
tree = {}
for l in open(TREE + ".SHA256SUMS"):
    if l.strip():
        h, p = l.split()
        tree[p[2:] if p.startswith("./") else p] = h
own = {f"c105_q/{f}": sha(f"{KITD}/c105_q/{f}") for f in RUNNER}
own["coreh_guard_v2.py"] = sha(GUARD[0])                      # the keeper runs it in the box base around the launcher
assert "coreh_guard_v2.py" not in tree, "the tree holds a guard of its own"
if not os.path.exists(SNAP):
    assert test or mode == "--snapshot", "code_c2/ is made by --snapshot before the kit manifest, never here"
    for p in tree:
        os.makedirs(os.path.dirname(f"{SNAP}/{p}") or SNAP, exist_ok=True)
        shutil.copy2(f"{TREE}/{p}", f"{SNAP}/{p}")
    os.makedirs(f"{SNAP}/c105_q")
    for f in RUNNER:
        shutil.copy2(f"{KITD}/c105_q/{f}", f"{SNAP}/c105_q/{f}")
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
for p, h in tree.items():
    assert snap[p] == h and sha(f"{SNAP}/{p}") == h, ("tree file differs in the snapshot", p)
for p, h in own.items():
    assert snap[p] == h and sha(f"{SNAP}/{p}") == h, ("runner file differs from the kit's", p)
if mode == "--snapshot":
    print(f"c2: snapshot {SNAP}: {len(snap)} files, SHA256SUMS sha256 {sha(f'{SNAP}/SHA256SUMS')}")
    sys.exit(0)
main_programs = {f"c105_q/{f}": sha(f"{KITD}/c105_q/{f}") for f in MAIN_PROGRAMS}
assert all(main_programs[k] == snap[k] for k in main_programs if k in snap), "a main-side copy differs from the snapshot's"

# --- c2: the kit manifest still holds, and it covers this snapshot, this generator and these platform files
if not test:
    assert PD.startswith(MB + "/") and os.path.isfile(KMAN) and os.path.isfile(KMAN + ".ots"), "kit manifest and its proof"
    km = {}
    for l in open(KMAN):
        if l.strip():
            h, p = l.rstrip("\n").split(None, 1)
            km[p.lstrip("*")] = h
    moved = [p for p, h in km.items() if not os.path.isfile(p) or sha(p) != h]
    assert not moved, ("kit manifest files moved since the freeze", moved[:5])
    for p in [f"{SNAP}/SHA256SUMS", SELF] + list(PLAT) + [f"{KITD}/c105_q/{f}" for f in MAIN_PROGRAMS]:
        assert p in km, ("the kit manifest does not list", p)
    fz = open(f"{GD}/C2-FREEZE.txt").readline().rstrip("\n")
    assert fz == f"PASS C2-FREEZE kit_manifest={sha(KMAN)[:8]} ots=ok design={sha(DESIGN)[:8]}", fz
assert not os.path.exists(f"{PD}/pw_s3_{regn}_FINAL.json"), "a registration already exists in " + PD

# --- the gate list and the pre-freeze run-scope verdicts
gates = json.load(open(GLIST))
prefix = "T" if test else "C2"
pre_run = [g for g in gates if g["scope"] == "run" and g["phase"] == "pre"]
mem, memg = {}, {}
for t in D["types"]:
    g = [x for x in pre_run if x["name"] == f"{prefix}-G6@{t}"]
    assert len(g) == 1, ("one G6 gate per type", t)
    line = open(f"{GD}/{os.path.basename(g[0]['file'])}").readline().rstrip("\n")
    assert line.startswith(f"PASS {prefix}-G6 ") and f" type={t} " in line and f" L={L} R={R} " in line, line
    mem[t] = int(line.rsplit("memorymax=", 1)[1])
    memg[t] = g[0]["file"]
if not test:                                                  # REDACTED_NAME B4.180 s3; REDACTED_NAME F3
    lo = D["seed_base"]
    hi = D["seed_base"] + D["seed_step_type"] * (len(D["types"]) - 1) + D["chunks"][D["types"][-1]] - 1
    sg = [x for x in pre_run if x["name"] == "C2-SEED"]
    assert len(sg) == 1, "one C2-SEED gate"
    sl = open(f"{GD}/{os.path.basename(sg[0]['file'])}").readline().rstrip("\n")
    want = (f"PASS C2-SEED block={lo}..{hi} formula={D['seed_base']}+{D['seed_step_type']}xtype+chunk "
            f"chunks={sum(D['chunks'].values())} ranges=")
    assert sl.startswith(want) and sl.endswith(" disjoint"), ("the C2-SEED verdict is not the FINAL's seed block", sl)
    assert any(x["name"] == "C2-G6-SESSION" for x in pre_run), "the gate list has no C2-G6-SESSION gate (REDACTED_NAME F3)"
os.makedirs(f"{PD}/gates", exist_ok=True)
os.makedirs(f"{PD}/pins", exist_ok=True)
os.makedirs(f"{PD}/reg", exist_ok=True)
for g in pre_run:
    shutil.copy2(f"{GD}/{os.path.basename(g['file'])}", f"{PD}/{g['file']}")
shutil.copy2(GLIST, f"{PD}/reg/{os.path.basename(GLIST)}")
shutil.copy2(TREE + ".SHA256SUMS", f"{PD}/pins/tree.SHA256SUMS")
shutil.copy2(BUILD_REC, f"{PD}/pins/BUILD_libskew_selinv.txt")
shutil.copy2(PLAT[0], f"{PD}/platform_ref.json")
shutil.copy2(PLAT[1], f"{PD}/platform_r2_ref.json")
CAN = json.load(open(PLAT[2]))
HV = json.load(open(HALTJ))                                   # the run halt's values (REDACTED_NAME's and REDACTED_NAME's numbers)
FS = HV.get("fail_safe") or {}
assert all(type(FS.get(k)) is int and FS[k] > 0 for k in ("box_age_s", "tokens_warn_s", "tokens_age_s", "tokens_launch_s")), \
    ("halt.fail_safe: four positive integer ages", FS)
for k in ("[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]", "[internal cost accounting omitted]"):
    assert type(HV.get(k)) in (int, float) and HV[k] >= 0, ("halt value", k, HV.get(k))
assert HV.get("price") == D["price"], ("the halt price is not the FINAL's box price", HV.get("price"))
assert test or HV["live_threshold_usd"] <= 14000, "the live threshold exceeds the item's $14,000 cap"
shutil.copy2(HALTJ, f"{PD}/reg/{os.path.basename(HALTJ)}")
if not test:
    for p in (DESIGN, KMAN, KMAN + ".ots"):
        shutil.copy2(p, f"{PD}/reg/{os.path.basename(p)}")

# --- the FINAL
box_files = {p: [f"{SNAP}/{p}", f"{BB}/{p}"] for p in sorted(snap)}
fin = dict(
    name=D["name"], status=("TEST registration" if test else "q = .105 characterization C2 registration (k8f, M4)"),
    drafted=now, kind="single", q=D["q"], L=L, R=R, Rm=R, mband=R + 1, types=D["types"], chunks=D["chunks"],
    chunk=D["chunk"], threads=3, driver="thr_driver.py", engine="code_r2", file_prefix=D["prefix"],
    seed_base=D["seed_base"], seed_step_type=D["seed_step_type"],
    seed_rule=f"seed = {D['seed_base']} + {D['seed_step_type']} x type index + chunk, type index in the order of types",
    memory_max_gb=mem, memory_gates=memg, nw_per_box=D["nw"], cap_gb=D["cap"], watchdog=D["watchdog"],
    canary_args=CANARY_ARGS, canary_sha256=CAN, platform_refs={"base": "platform_ref.json", "r2": "platform_r2_ref.json"},
    gate_prefix=prefix, launch_gates=gates,
    launch_gates_source={"file": f"reg/{os.path.basename(GLIST)}", "sha256": sha(GLIST)},
    pins={"tree_manifest": {"file": "pins/tree.SHA256SUMS", "sha256": sha(TREE + ".SHA256SUMS")},
          "records": {"build": {"file": "pins/BUILD_libskew_selinv.txt", "sha256": sha(BUILD_REC)}},
          "tree_files": len(tree)},
    engine_tree={"dir": TREE, "manifest_sha256": sha(TREE + ".SHA256SUMS")},
    fleet={"boxes": D["fleet"], "zone": D["zone"]}, box_base=BB,
    halt=dict(HV, source={"file": f"reg/{os.path.basename(HALTJ)}", "sha256": sha(HALTJ)}),
    launch_order="increasing chunk / N_t as exact fractions, ties by type index (q = .104's key); the fleet queue deals "
                 "the list in that order (c105_q/assign_c105.py)",
    main_programs=main_programs, generator={"file": SELF, "sha256": sha(SELF)},
    box_files=box_files,
    sha256=dict({p: snap[p] for p in snap}, **{g["file"]: sha(f"{PD}/{g['file']}") for g in pre_run}))
if not test:
    fin["design"] = {"file": f"reg/{os.path.basename(DESIGN)}", "sha256": sha(DESIGN)}
    fin["kit_manifest"] = {"file": f"reg/{os.path.basename(KMAN)}", "sha256": sha(KMAN),
                           "ots": f"reg/{os.path.basename(KMAN)}.ots"}
    if mode == "--checked":
        fin["candidate_check"] = argv[2]
fp = f"{PD}/pw_s3_{regn}_FINAL.json"
with open(fp, "x") as f:
    json.dump(fin, f, indent=1)
r = subprocess.run([sys.executable, "-I", "-B", f"{KITD}/c105_q/check_gates_v2.py", fp, PD, "--phase", "pre"],
                   capture_output=True, text=True)
print(r.stdout.strip().splitlines()[-1] if r.stdout.strip() else r.stderr[-300:])
if r.returncode != 0:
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
print(f"{regn}: FINAL {fp} sha256 {sha(fp)[:16]}; {len(box_files)} box files; {len(files)} package files in ots_freeze/SHA256SUMS "
      f"({sha(f'{PD}/ots_freeze/SHA256SUMS')[:16]}): stamp it before the first chunk")
