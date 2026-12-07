"""REDACTED_NAME desk (written by successor REDACTED_NAME): host00 test of kit/gen_c105_final_v4.py, the certificate's frames-kind
FINAL generator, in its TEST mode (registration t105, gate prefix T, the real pin tree_k10pin, s1drv and runner files).
Stub values appear only here. The planted decision output uses rule v7's own numbers from REDACTED_NAME's test run
(REDACTED_NAME/M/REDACTED_LABEL/test_decide_r6_out.txt, case (5)): binding M3c-off, L 658, bulk n 120000 with looks [75040, 112560, 150080]
and c [1, 7, 14], edge n 20000 with looks [12560, 18840, 25120] and c [-1, 2, 7]; the generator must reproduce these c_j
[internal cost accounting omitted]
Checks on the TEST FINAL (F1-F13): kind, geometry, levels; frames and looks; eps*; seed, MemoryMax gates; the fleet with
zones; drivers and box files; the pin records; the watchdog rule; the C2 box facts; the freeze list; make_c105_jobs.py's
frames list (5,008 lines, seeds, order, targets, MemoryMax); an_cert_c105.py's own look check (c_j = kmax, 21 looks) on
the FINAL; check_gates_v2 --phase pre. Refusals (X1-X9, each on its own fresh inputs, no FINAL written): an altered c_j,
looks off the n_max rule, a DEFERRED decision, a level line of another L, a seed verdict of another base, a REG text
without the DECISION line, a fleet zone outside REDACTED_REGION, a fleet name twice, a B2 verdict of another L, a MemoryMax above
cap_gb.
usage: test_gen_c105_v4.py OUT_DIR      (OUT_DIR must not exist; it is the only folder written)"""
import json, os, re, sys, shutil, subprocess, hashlib
from decimal import Decimal

PY = sys.executable
KIT = os.path.dirname(os.path.abspath(__file__))
GEN = f"{KIT}/gen_c105_final_v4.py"
MB = "REDACTED_PATH/cert105"
OUT = os.path.abspath(sys.argv[1])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT), ("OUT_DIR must be new and under REDACTED_NAME/cert105", OUT)
os.makedirs(OUT)
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
C2F = json.load(open(f"{MB}/prereg_c2/pw_s3_c2_FINAL.json"))
SB = 9_797_900_007                                             # TEST seed base
DEC_B = "DECISION: L = 658, bulk n = 120000, edge n = 20000, risk 0.0620, worst case $2,543, total $6,106 <= $14,000 (levels M3c-off)"
DEC_O = "(recorded, not binding) DECISION: L = 650, bulk n = 120000, edge n = 20000, risk 0.0496, worst case $2,404, total $5,934 <= $14,000 (levels M3c)"
LV_OFF = ("  M3c-off: L 658 (R 986), bulk n 120000 (looks [75040, 112560, 150080], c [1, 7, 14]), edge n 20000 (looks "
          "[internal cost accounting omitted]")
LV_M3C = ("  M3c: L 650 (R 974), bulk n 120000 (looks [75040, 112560, 150080], c [1, 7, 15]), edge n 20000 (looks "
          "[internal cost accounting omitted]")
B2 = {"bulk": (70, "400.0"), "L": (120, "1100.0"), "R": (121, "1090.0")}   # TEST MemoryMax GiB and t_pw_s
fails = []


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    if not ok:
        fails.append(name)


def make_run(run, mut=None):
    """the TEST inputs in RUN; mut(kind, text) may alter one input's text"""
    m = mut or (lambda k, t: t)
    for d in ("reg", "gates", "platform", "canary"):
        os.makedirs(f"{run}/{d}")

    def w(rel, kind, text):
        with open(f"{run}/{rel}", "x") as f:
            f.write(m(kind, text))
    w("decide.txt", "decide", "inputs: TEST stand-in header (the generator reads only the level and DECISION lines)\n"
      + "C2 counts (n, flags, longs, bad): TEST\n" + LV_M3C + "\n" + LV_OFF + "\n" + DEC_O + "\n" + DEC_B + "\n")
    w("seed_record.json", "seed", json.dumps({"seed_base": SB, "draws": 1, "note": "TEST"}) + "\n")
    w("reg/REG_q105_vTEST.md", "reg", f"# TEST REG text\nits last line, verbatim: \"{DEC_B}\".\nFILL: seed_base = {SB} after 1 draw(s)\n")
    chunks = 3752 + 628 + 628
    w("gates/T-SEED.txt", "seed_gate", f"PASS T-SEED q=0.105 base={SB} block={SB}..{SB + 2_000_627} formula={SB}+1000000xkind+chunk "
      f"kinds=3 chunks={chunks} draws=1 record=00000000 ranges=0 disjoint\n")
    for k, (g, t) in B2.items():
        w(f"gates/T-S1-B2@{k}.txt", f"b2_{k}", f"PASS T-S1-B2 q=0.105 kind={k} L=658 R=986 eng=code_r2 K=3 samples=3 "
          f"peak_rss_mb=1000 t_pw_s={t} memorymax={g}\n")
    gl = [{"name": "T-SEED", "aliases": [], "file": "gates/T-SEED.txt", "phase": "pre", "scope": "run", "line": "first",
           "pass": r"^PASS T-SEED q=0\.105 base=\d+ block=\d+\.\.\d+ formula=\d+\+1000000xkind\+chunk kinds=3 chunks=\d+ "
                   r"draws=\d+ record=[0-9a-f]{8} ranges=\d+ disjoint$", "source": "TEST source: T-SEED"}]
    for k in B2:
        gl.append({"name": f"T-S1-B2@{k}", "aliases": ["T-S1-B2"], "file": f"gates/T-S1-B2@{k}.txt", "phase": "pre",
                   "scope": "run", "line": "first",
                   "pass": rf"^PASS T-S1-B2 q=0\.105 kind={k} L=658 R=986 eng=code_r2 K=3 samples=3 peak_rss_mb=\d+ "
                           r"t_pw_s=\d+\.\d memorymax=\d+$", "source": "TEST source: T-S1-B2 per frame kind"})
    gl.append({"name": "T-PINS", "aliases": [], "file": "gates_box/{box}/T-PINS.txt", "phase": "pre", "scope": "box",
               "line": "first", "pass": r"^PASS T-PINS box=\S+ .*$", "source": "TEST source: T-PINS"})
    w("gates/launch_gates_TEST.json", "glist", json.dumps(gl, indent=1) + "\n")
    for rel in ("platform/platform_ref.json", "platform/platform_r2_ref.json", "canary/canary_sha256.json"):
        w(rel, "plat", json.dumps({"TEST": rel}) + "\n")
    w("fleet.txt", "fleet", "# NAME ZONE (TEST)\ntest-box-1 REDACTED_ZONE\ntest-box-2 REDACTED_ZONE\n")
    w("halt_test.json", "halt", json.dumps({"price": C2F["halt"]["price"], "margin_usd": 50, "worst_usd": 3000,
                                            "[internal cost accounting omitted]": 100, "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 13000,
                                            "fail_safe": {"box_age_s": 3600, "tokens_warn_s": 8100,
                                                          "tokens_age_s": 16200, "tokens_launch_s": 1800}}) + "\n")


def gen(run):
    return subprocess.run([PY, "-I", "-B", GEN, "t105", "--test", run], capture_output=True, text=True)


# --- the good TEST registration
run = f"{OUT}/run_ok"
make_run(run)
g = gen(run)
open(f"{OUT}/gen_ok.out", "x").write(g.stdout + g.stderr)
fp = f"{run}/W/prereg_t105/pw_s3_t105_FINAL.json"
check("F0 the generator exits 0 and writes the FINAL", g.returncode == 0 and os.path.isfile(fp))
if not os.path.isfile(fp):
    print((g.stdout + g.stderr)[-1500:])
    print("TEST GEN V4: FAIL"); sys.exit(1)
F = json.load(open(fp))
PD = os.path.dirname(fp)
check("F1 kind frames, L 658, R = Rm 986, mband 987, levels M3c-off, 7 types",
      (F["kind"], F["L"], F["R"], F["Rm"], F["mband"], F["levels"], F["types"]) ==
      ("frames", 658, 986, 986, 987, "M3c-off", ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]))
wl = {"bulk": ([75040, 112560, 150080], [1, 7, 14]), "edge": ([12560, 18840, 25120], [-1, 2, 7])}
ok = F["frames"] == {"bulk": 3752, "L": 628, "R": 628} and F["chunk"] == 40
for t in F["types"]:
    nj, cj = wl["bulk" if t == "bulk" else "edge"]
    ok &= F["looks"][t] == [{"j": j + 1, "n": n, "chunks": n // 40, "c": c} for j, (n, c) in enumerate(zip(nj, cj))]
    ok &= F["n_max"][t] == nj[-1] and F["n"][t] == (120000 if t == "bulk" else 20000)
check("F2 frames bulk 3752 / L 628 / R 628; looks and c_j of rule v7's output; n_max", ok)
ee = float(Decimal("4.5") * Decimal("3.54e-4"))
check("F3 eps* M3c-off: bulk 3.54e-4, edges 4.5 x 3.54e-4; alpha 1e-9 and 1e-9/3",
      F["eps_star"] == dict({"bulk": 3.54e-4}, **{t: ee for t in F["types"][1:]}) and F["alpha_type"] == 1e-9
      and F["alpha_look"] == 1e-9 / 3)
check("F4 seed_base, step 10^6, MemoryMax per kind from the B2 verdicts and their gate files",
      F["seed_base"] == SB and F["seed_step_type"] == 1_000_000 and F["memory_max_gb"] == {k: v[0] for k, v in B2.items()}
      and F["memory_gates"] == {k: f"gates/T-S1-B2@{k}.txt" for k in B2})
check("F5 fleet: boxes with their zones, no single zone",
      F["fleet"]["boxes"] == ["test-box-1", "test-box-2"] and F["fleet"]["zones"] == {"test-box-1": "REDACTED_ZONE",
      "test-box-2": "REDACTED_ZONE"} and "zone" not in F["fleet"])
bf = F["box_files"]
snap = f"{run}/code_t105"
ok = F["driver"] == "thr_driver.py" and F["frame_driver"] == {"file": "s1drv/s1drv.py", "replay": "s1drv/s1replay.py"}
ok &= all(k in bf for k in ("s1drv/s1drv.py", "s1drv/s3pj.py", "s1drv/s1replay.py", "coreh_guard_v2.py",
                            "c105_q/sched_c105.py", "thr_driver.py", "r2thr.py", "libskew_selinv_k10.so"))
ok &= all(F["sha256"][k] == sha(f"{snap}/{k}") for k in bf) and len(bf) == F["pins"]["tree_files"] + 13
ok &= sha(f"{snap}/s1drv/s1drv.py") == sha(f"{MB}/s1drv/s1drv.py")
check("F6 driver thr_driver.py + frame_driver s1drv; box files = 87 tree + 9 runner + 3 s1drv + guard, at their sha256", ok)
pin = "REDACTED_PATH/A/REDACTED_NAME_REDACTED_LABEL/pin_k10"
ok = F["pins"]["tree_manifest"]["sha256"].startswith("REDACTED_SHA") and F["pins"]["tree_files"] == 87
for k, p in {"build": f"{pin}/tree_k10pin/BUILD_libskew_selinv_k10.txt", "freeze": f"{pin}/tree_k10pin.FREEZE.txt",
             "pin_record": f"{pin}/A4_PIN_k10_v1.md"}.items():
    ok &= F["pins"]["records"][k]["sha256"] == sha(p) == sha(f"{PD}/{F['pins']['records'][k]['file']}")
check("F7 pins: tree_k10pin manifest REDACTED_SHA (87 files), BUILD, FREEZE and the pin record in pins/", ok)
c2t = float(re.search(r" t_pw_s=(\d+\.\d+) ", open(f"{MB}/gates_c2/C2-G6@bulk.txt").readline()).group(1))
r = 1100.0 / c2t
want = {k: max(v, 100 * int(-(-v * r // 100))) for k, v in C2F["watchdog"].items()}   # ceil to 100 s, floor C2's
check("F8 watchdog: C2's limits x (1100.0 / C2-G6 bulk t_pw_s), rounded up to 100 s", F["watchdog"] == want)
check("F9 nw_per_box, cap_gb, canary_args and price equal to the C2 FINAL's",
      (F["nw_per_box"], F["cap_gb"], F["canary_args"], F["halt"]["price"]) ==
      (C2F["nw_per_box"], C2F["cap_gb"], C2F["canary_args"], C2F["halt"]["price"]))
fl = {l.split()[1]: l.split()[0] for l in open(f"{PD}/ots_freeze/SHA256SUMS") if l.strip()}
check("F10 DESIGN_SHA256 = the FINAL's sha256; the freeze list holds the FINAL, the gates and reg/ inputs",
      open(f"{PD}/DESIGN_SHA256").read().strip() == sha(fp) and fl.get("pw_s3_t105_FINAL.json") == sha(fp)
      and all(f"gates/{n}.txt" in fl for n in ("T-SEED", "T-S1-B2@bulk", "T-S1-B2@L", "T-S1-B2@R"))
      and all(f"reg/{n}" in fl for n in ("decide.txt", "seed_record.json", "launch_gates_TEST.json", "fleet.txt", "halt_test.json")))
jl = subprocess.run([PY, "-I", "-B", f"{KIT}/c105_q/make_c105_jobs.py", fp, "-"], capture_output=True, text=True)
lines = [l.split() for l in jl.stdout.splitlines() if l.strip()]
ik, full = {"bulk": 0, "L": 1, "R": 2}, {"bulk": "bulk", "L": "L0,L1,L2,bulk", "R": "R0,R1,R2,bulk"}
ok = jl.returncode == 0 and len(lines) == 5008
cnt = {"bulk": 0, "L": 0, "R": 0}
for t in lines if ok else []:
    kind, tg, seed = t[11], t[12], int(t[14])                 # t[13] = NSAMP; the chunk is in OUT's name
    ch = int(re.search(r"_c(\d{5})\.jsonl$", t[2]).group(1))
    cnt[kind] += 1
    ok &= t[3] == "s1drv/s1drv.py" and tg == full[kind] and seed == SB + 1_000_000 * ik[kind] + ch and t[13] == "40" \
        and int(t[0]) == B2[kind][0] and t[2] == t[15] == f"res_c105/t105_{kind}_c{ch:05d}.jsonl"
first4 = [(t[11], t[2][-11:-6]) for t in lines[:4]]
ok &= cnt == {"bulk": 3752, "L": 628, "R": 628} and first4 == [("bulk", "00000"), ("L", "00000"), ("R", "00000"), ("bulk", "00001")]
check("F11 make_c105_jobs: 5,008 frames lines, kinds 3752/628/628, seeds base + 10^6 x i_k + chunk, launch order", ok)
os.makedirs(f"{OUT}/an_empty")
open(f"{OUT}/dealt_empty.txt", "x").close()
an = subprocess.run([PY, "-I", "-B", f"{KIT}/c105_q/an_cert_c105.py", fp, f"{OUT}/an_empty", "--dealt", f"{OUT}/dealt_empty.txt"],
                    capture_output=True, text=True)
open(f"{OUT}/an_empty.out", "x").write(an.stdout + an.stderr)
lk = re.findall(r"c_j (-?\d+), kmax (-?\d+)", an.stdout)
un = re.findall(r"union \S+ \(<= alpha_type 1e-09: yes\)", an.stdout)
check("F12 an_cert_c105.py's own look check on the FINAL: 21 looks with c_j = kmax, 7 unions within 1e-9",
      len(lk) == 21 and all(a == b for a, b in lk) and len(un) == 7)
cg = subprocess.run([PY, "-I", "-B", f"{KIT}/c105_q/check_gates_v2.py", fp, PD, "--phase", "pre"], capture_output=True, text=True)
check("F13 check_gates_v2 --phase pre: GATES OK 4/4", cg.returncode == 0 and "GATES OK 4/4" in cg.stdout)

# --- refusals, each on fresh inputs
cases = {
    "X1 an altered c_j": ("decide", lambda t: t.replace("c [1, 7, 14]", "c [1, 8, 14]")),
    "X2 looks off the n_max rule": ("decide", lambda t: t.replace("(R 986), bulk n 120000 (looks [75040,", "(R 986), bulk n 120000 (looks [75000,")),
    "X3 a DEFERRED decision": ("decide", lambda t: t.replace(DEC_B, "DECISION: DEFERRED (D6: no design reaches risk <= 0.07 on the grid; levels M3c-off)")),
    "X4 a level line of another L": ("decide", lambda t: t.replace("  M3c-off: L 658 (R 986)", "  M3c-off: L 650 (R 974)")),
    "X5 a seed verdict of another base": ("seed_gate", lambda t: t.replace(f"base={SB} ", f"base={SB + 1000} ")),
    "X6 a REG text without the DECISION line": ("reg", lambda t: t.replace(DEC_B, "DECISION: (missing)")),
    "X7 a fleet zone outside REDACTED_REGION": ("fleet", lambda t: t.replace("test-box-2 REDACTED_ZONE", "test-box-2 europe-west3-a")),
    "X7b a fleet name twice": ("fleet", lambda t: t.replace("test-box-2 REDACTED_ZONE", "test-box-1 REDACTED_ZONE")),
    "X8 a B2 verdict of another L": ("b2_L", lambda t: t.replace("L=658 R=986", "L=650 R=974")),
    "X9 a MemoryMax above cap_gb": ("b2_R", lambda t: t.replace("memorymax=121", "memorymax=9999")),
}
for i, (name, (kind, fn)) in enumerate(cases.items()):
    rr = f"{OUT}/run_x{i}"
    make_run(rr, lambda k, t, kind=kind, fn=fn: fn(t) if k == kind else t)
    changed = any(open(os.path.join(dp, f)).read() != open(os.path.join(dp.replace(rr, run), f)).read()
                  for dp, _, fs in os.walk(rr) for f in fs if not dp.startswith(f"{rr}/W") and not dp.startswith(f"{rr}/code_t105"))
    gx = gen(rr)
    open(f"{OUT}/gen_x{i}.out", "x").write(gx.stdout + gx.stderr)
    check(f"{name}: refused, no FINAL", changed and gx.returncode != 0
          and not os.path.exists(f"{rr}/W/prereg_t105/pw_s3_t105_FINAL.json"))
print(f"fails {len(fails)}")
print("TEST GEN V4: PASS" if not fails else "TEST GEN V4: FAIL " + "; ".join(fails))
sys.exit(1 if fails else 0)
