"""Generator of a q = .105 kit registration package (REDACTED_NAME, REDACTED_NAME/cert105): the snapshot code tree for the boxes (the
pinned engine tree's files byte-identical plus the runner c105_q/), the FINAL JSON pw_s3_<REGN>_FINAL.json and its
freeze package in PD (the margin study's kit/make_m103_design.py, reduced to what the c105 kit reads).
- REGN c2: the characterization C2 of GO_q105_v1 on the k8f tree (REDACTED_NAME's word of 2026-11-26T07:33Z), single-type frames,
  REDACTED_NAME's C2 design: q 0.105, (L, R) = (594, 890), bulk 3,000 chunks and 250 per edge type of 40 samples, seeds
  9,950,000,000 + 1,000,000 x type index + chunk, files c105_<type>_L594_R890_c<chunk:04d>.jsonl, K = 3, on the M4 fleet.
  The design values are anchored in REDACTED_NAME's frozen design text (DESIGN_PIN below, filled when it is frozen).
- REGN t105: a TEST registration for the local end-to-end test (kit/test_c105_local.sh): tiny sizes on the same engine.
Package contents: the FINAL (every field the kit reads), DESIGN_SHA256, pins/ (the tree manifest and its records),
the platform references, gates/ (the pre-freeze run-scope verdict files, copied from GD), reg/ (REDACTED_NAME's frozen design
files, c2 only), and ots_freeze/SHA256SUMS over all of them, to be OTS-stamped before the first chunk. check_gates_v2.py
FINAL PD --phase pre must pass, otherwise the FINAL is renamed .REFUSED and no freeze list is written.
usage:
  python -I -B gen_c105_final.py c2 --candidate | --checked TEXT
  python -I -B gen_c105_final.py t105 --test RUN      (RUN holds gates/, canary/, platform/ made by the test)"""
import json, hashlib, datetime, sys, os, shutil, subprocess

SUB = "REDACTED_PATH"
MB = f"{SUB}/REDACTED_NAME/cert105"
KITD = os.path.dirname(os.path.abspath(__file__))
TREE = f"{SUB}/REDACTED_NAME/kopt/k8/tree_selinv_k8f"
TREE_SUMS = "REDACTED_SHA"                                       # sha256 first 8 of the k8f manifest (REDACTED_NAME, REDACTED_NAME's word)
BUILD_REC = f"{SUB}/REDACTED_NAME/kopt/k8/BUILD_libskew_selinv.txt"
RUNNER = ["make_c105_jobs.py", "sched_c105.py", "c105_launch.sh", "box_gates_c105.py", "verify_box_c105.py",
          "check_gates_v2.py", "ots_check_c105.py", "sync_to_box_c105.sh", "assign_c105.py"]
GUARD = ("REDACTED_PATH/cc50/rung3/shared_tools/coreh_guard_v2_20261023T0655Z/coreh_guard_v2.py", "c2217ca1")
TYPES7 = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
FLEET = [f"node{i:02d}" for i in range(1, 21)]
CANARY_ARGS = ["0.102", "8", "15", "15", "16", "60", "777"]
DESIGN_PIN = None                                            # (path, sha256) of REDACTED_NAME's frozen C2 design: set at freeze
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
stamp = now.replace("-", "").replace(":", "")

regn = sys.argv[1]
mode = sys.argv[2] if len(sys.argv) > 2 else ""
assert regn in ("c2", "t105"), regn
assert (regn == "t105" and mode == "--test" and len(sys.argv) == 4) or \
       (regn == "c2" and ((mode == "--candidate" and len(sys.argv) == 3) or (mode == "--checked" and len(sys.argv) == 4))), sys.argv
test = mode == "--test"
assert sha(TREE + ".SHA256SUMS").startswith(TREE_SUMS), "the k8f manifest"
if test:
    RUN = os.path.abspath(sys.argv[3])
    SNAP, PD, BB, GD = f"{RUN}/code_t105", f"{RUN}/W/prereg_t105", f"{RUN}/W", f"{RUN}/gates"
    D = dict(name="TEST-NOT-A-REGISTRATION", q=0.105, L=8, R=11, types=["bulk", "L0", "R0"],
             chunks={"bulk": 6, "L0": 2, "R0": 2}, chunk=3, seed_base=9_797_600_000, seed_step_type=10_000,
             nw=4, cap=16, watchdog=dict(job_maxsec=3600, sample_maxsec=600, rerun_maxsec=120), fleet=["test-box-0"],
             zone="REDACTED_ZONE", prefix="t105", price=2.329)
    PLAT = (f"{RUN}/platform/platform_ref.json", f"{RUN}/platform/platform_r2_ref.json")
    CAN = json.load(open(f"{RUN}/canary/canary_sha256.json"))
    GLIST = f"{GD}/launch_gates_TEST.json"
else:
    assert DESIGN_PIN is not None, "REDACTED_NAME's frozen C2 design is not pinned yet"
    SNAP = f"{MB}/code_c2"
    PD = f"{MB}/prereg_c2_candidate_{stamp}" if mode == "--candidate" else f"{MB}/prereg_c2"
    BB, GD = "REDACTED_PATH/c2", f"{MB}/gates_c2"
    D = dict(name="pw_s3_c2_FINAL", q=0.105, L=594, R=890, types=TYPES7,
             chunks=dict({"bulk": 3000}, **{t: 250 for t in TYPES7[1:]}), chunk=40, seed_base=9_950_000_000,
             seed_step_type=1_000_000, nw=37, cap=2600, watchdog=dict(job_maxsec=86400, sample_maxsec=3600, rerun_maxsec=2700),
             fleet=FLEET, zone="REDACTED_ZONE", prefix="c105", price=2.329)
    PLAT = (f"{MB}/platform_m4_k8f/platform_ref.json", f"{MB}/platform_m4_k8f/platform_r2_ref.json")
    CAN = json.load(open(f"{MB}/platform_m4_k8f/canary_sha256.json"))
    GLIST = f"{GD}/launch_gates_c2.json"
assert not os.path.exists(f"{PD}/pw_s3_{regn}_FINAL.json"), "a registration already exists in " + PD
L, R = D["L"], D["R"]
assert 2 * R == 3 * L - 2

# --- the snapshot: the tree's files byte-identical and the runner c105_q/, nothing else (built once, then checked)
tree = {}
for l in open(TREE + ".SHA256SUMS"):
    if l.strip():
        h, p = l.split()
        tree[p[2:] if p.startswith("./") else p] = h
assert sha(GUARD[0]).startswith(GUARD[1]), "the core-h guard"
own = {f"c105_q/{f}": sha(f"{KITD}/c105_q/{f}") for f in RUNNER}
own["coreh_guard_v2.py"] = sha(GUARD[0])                      # the keeper runs it in the box base around the launcher
assert "coreh_guard_v2.py" not in tree, "the tree holds a guard of its own"
if not os.path.exists(SNAP):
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
if not test:
    shutil.copy2(DESIGN_PIN[0], f"{PD}/reg/{os.path.basename(DESIGN_PIN[0])}")
    assert sha(DESIGN_PIN[0]) == DESIGN_PIN[1], "REDACTED_NAME's design"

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
    fleet={"boxes": D["fleet"], "zone": D["zone"]}, box_base=BB, halt={"price": D["price"]},
    launch_order="increasing chunk / N_t as exact fractions, ties by type index (q = .104's key); the fleet queue deals "
                 "the list in that order (c105_q/assign_c105.py)",
    box_files=box_files,
    sha256=dict({p: snap[p] for p in snap}, **{g["file"]: sha(f"{PD}/{g['file']}") for g in pre_run}))
if not test:
    fin["design"] = {"file": f"reg/{os.path.basename(DESIGN_PIN[0])}", "sha256": DESIGN_PIN[1]}
    if mode == "--checked":
        fin["candidate_check"] = sys.argv[3]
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
