"""test_gen_c105_v6.py = test_gen_c105_v5.py (REDACTED_SHA) for kit/gen_c105_final_v6.py (v5 + the dealing-order programs and the
time halt; REDACTED_NAME desk, written by successor REDACTED_NAME), the same TEST inputs with "time_halt_h": 100 in halt_test.json. Checks:
  V1 v6 exits 0; main_programs = make_c105_jobs, assign_c105, look_c105_v2, merge_c105, an_cert_c105_v2 (c105_q/) at the kit's
     sha256; analysis = c105_q/an_cert_c105_v2.py at its sha256 with the --queue / --go-halt usage; halt.time_halt_h 100;
     look_design recorded as in v5
  V2 the v6 FINAL equals the v5 FINAL on the same inputs on every key but drafted, generator, main_programs, analysis and
     launch_order
  X1 halt JSON without time_halt_h: refused, no FINAL   X2 time_halt_h 100.5: refused   X3 time_halt_h 121: refused
The text of the v5 test follows.
REDACTED_NAME desk (written by successor REDACTED_NAME): test of kit/gen_c105_final_v5.py (v4 + the look design) in TEST mode on the M3c
sample inputs (REDACTED_NAME's own M3c DECISION line, as w2runs/make_m3c_sample.py builds them; TEST values only), with
RUN/look_design.json made by kit/look_design_c105.py from the same decision output. Checks:
  V1 v5 exits 0; the FINAL records "look_design" {file reg/look_design.json, sha256 of the JSON}; the copy in reg/ and the
     freeze list hold it
  V2 the v5 FINAL equals the v4 FINAL on the same inputs on every key but drafted, generator and look_design (v5 = v4 + it)
  X1 a look design with one c_j changed: refused, no FINAL     X2 the look design of the other level set (M3c-off): refused
  X3 no look design: refused
usage: test_gen_c105_v6.py OUT_DIR     (OUT_DIR must not exist; the only folder written)"""
import hashlib, json, os, shutil, subprocess, sys

MB = "REDACTED_PATH/cert105"
OUT = os.path.abspath(sys.argv[1])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY = sys.executable
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
C2F = json.load(open(f"{MB}/prereg_c2/pw_s3_c2_FINAL.json"))
SB = 9_797_900_007
DEC_B = "DECISION: L = 650, bulk n = 120000, edge n = 20000, risk 0.0496, worst case $2,404, total $5,934 <= $14,000 (levels M3c)"
DEC_O = "(recorded, not binding) DECISION: L = 658, bulk n = 120000, edge n = 20000, risk 0.0620, worst case $2,543, total $6,106 <= $14,000 (levels M3c-off)"
LV_M3C = ("  M3c: L 650 (R 974), bulk n 120000 (looks [75040, 112560, 150080], c [1, 7, 15]), edge n 20000 (looks "
          "[internal cost accounting omitted]")
LV_OFF = ("  M3c-off: L 658 (R 986), bulk n 120000 (looks [75040, 112560, 150080], c [1, 7, 14]), edge n 20000 (looks "
          "[internal cost accounting omitted]")
DEC_OFF_B = "DECISION: L = 658, bulk n = 120000, edge n = 20000, risk 0.0620, worst case $2,543, total $6,106 <= $14,000 (levels M3c-off)"
B2 = {"bulk": (70, "400.0"), "L": (120, "1100.0"), "R": (121, "1090.0")}
env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
fails = []


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    fails.extend([] if ok else [name])


def make_run(run, decide_text, th=100):
    for d in ("reg", "gates", "platform", "canary"):
        os.makedirs(f"{run}/{d}")

    def w(rel, text):
        with open(f"{run}/{rel}", "x") as f:
            f.write(text)
    w("decide.txt", decide_text)
    w("seed_record.json", json.dumps({"seed_base": SB, "draws": 1, "note": "TEST"}) + "\n")
    w("reg/REG_q105_vTEST.md", f"# TEST REG text\nits last line, verbatim: \"{DEC_B}\".\nFILL: seed_base = {SB} after 1 draw(s)\n")
    w("gates/T-SEED.txt", f"PASS T-SEED q=0.105 base={SB} block={SB}..{SB + 2_000_627} formula={SB}+1000000xkind+chunk kinds=3 "
      "chunks=5008 draws=1 record=00000000 ranges=0 disjoint\n")
    for k, (g, t) in B2.items():
        w(f"gates/T-S1-B2@{k}.txt", f"PASS T-S1-B2 q=0.105 kind={k} L=650 R=974 eng=code_r2 K=3 samples=3 peak_rss_mb=1000 t_pw_s={t} memorymax={g}\n")
    gl = [{"name": "T-SEED", "aliases": [], "file": "gates/T-SEED.txt", "phase": "pre", "scope": "run", "line": "first",
           "pass": r"^PASS T-SEED q=0\.105 base=\d+ block=\d+\.\.\d+ formula=\d+\+1000000xkind\+chunk kinds=3 chunks=\d+ draws=\d+ "
                   r"record=[0-9a-f]{8} ranges=\d+ disjoint$", "source": "TEST source: T-SEED"}]
    gl += [{"name": f"T-S1-B2@{k}", "aliases": ["T-S1-B2"], "file": f"gates/T-S1-B2@{k}.txt", "phase": "pre", "scope": "run",
            "line": "first", "pass": rf"^PASS T-S1-B2 q=0\.105 kind={k} L=650 R=974 eng=code_r2 K=3 samples=3 peak_rss_mb=\d+ "
                                     r"t_pw_s=\d+\.\d memorymax=\d+$", "source": "TEST source: T-S1-B2 per frame kind"} for k in B2]
    w("gates/launch_gates_TEST.json", json.dumps(gl, indent=1) + "\n")
    for rel in ("platform/platform_ref.json", "platform/platform_r2_ref.json", "canary/canary_sha256.json"):
        w(rel, json.dumps({"TEST": rel}) + "\n")
    w("fleet.txt", "# NAME ZONE (TEST)\ntest-box-1 REDACTED_ZONE\ntest-box-2 REDACTED_ZONE\n")
    hv = {"price": C2F["halt"]["price"], "margin_usd": 50, "worst_usd": 3000, "spent_usd": 100,
          "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 13000, "[internal cost accounting omitted]": {"[internal cost accounting omitted]": 3600,
          "tokens_warn_s": 8100, "tokens_age_s": 16200, "tokens_launch_s": 1800}}
    if th is not None:
        hv["time_halt_h"] = th
    w("halt_test.json", json.dumps(hv) + "\n")


def look(decide_path, out):
    return subprocess.run([PY, "-I", "-B", f"{MB}/kit/look_design_c105.py", decide_path, out], capture_output=True, text=True, env=env)


def gen(ver, run):
    return subprocess.run([PY, "-I", "-B", f"{MB}/kit/gen_c105_final_{ver}.py", "t105", "--test", run], capture_output=True, text=True, env=env)


DT = "inputs: TEST\nC2 counts: TEST\n" + LV_M3C + "\n" + LV_OFF + "\n" + DEC_O + "\n" + DEC_B + "\n"
KD = f"{MB}/kit/c105_q"
run = f"{OUT}/v6"
make_run(run, DT)
look(f"{run}/decide.txt", f"{run}/look_design.json")
g6 = gen("v6", run)
open(f"{OUT}/v6.out", "x").write(g6.stdout + g6.stderr)
fp = f"{run}/W/prereg_t105/pw_s3_t105_FINAL.json"
F6 = json.load(open(fp)) if os.path.isfile(fp) else {}
mp = {f"c105_q/{f}": sha(f"{KD}/{f}") for f in ("make_c105_jobs.py", "assign_c105.py", "look_c105_v2.py", "merge_c105.py", "an_cert_c105_v2.py")}
an = {"program": "c105_q/an_cert_c105_v2.py", "sha256": sha(f"{KD}/an_cert_c105_v2.py"),
      "usage": "an_cert_c105_v2.py FINAL.json RESDIR --queue QUEUE_DIR --sums SUMS --kit-log DECISIONS.log --go-halt GOHALT_LOG"}
check("V1 v6 exits 0; main_programs and analysis pin the v2 programs at the kit's sha256; halt.time_halt_h 100; look_design",
      g6.returncode == 0 and F6.get("main_programs") == mp and F6.get("analysis") == an and F6.get("halt", {}).get("time_halt_h") == 100
      and F6.get("look_design") == {"file": "reg/look_design.json", "sha256": sha(f"{run}/look_design.json")})
run5 = f"{OUT}/v5"
make_run(run5, DT)
look(f"{run5}/decide.txt", f"{run5}/look_design.json")
g5 = gen("v5", run5)
F5 = json.load(open(f"{run5}/W/prereg_t105/pw_s3_t105_FINAL.json")) if g5.returncode == 0 else {}
strip = lambda d: {k: v for k, v in d.items() if k not in ("drafted", "generator", "main_programs", "analysis", "launch_order")}  # noqa: E731
same = F5 and F6 and json.dumps(strip(F5), sort_keys=True).replace(run5, "RUN") == json.dumps(strip(F6), sort_keys=True).replace(run, "RUN")
check("V2 the v6 FINAL equals the v5 FINAL on every key but drafted, generator, main_programs, analysis and launch_order", bool(same))
for i, (name, th) in enumerate((("X1 halt JSON without time_halt_h", None), ("X2 time_halt_h 100.5", 100.5), ("X3 time_halt_h 121", 121))):
    rr = f"{OUT}/x{i}"
    make_run(rr, DT, th)
    look(f"{rr}/decide.txt", f"{rr}/look_design.json")
    gx = gen("v6", rr)
    open(f"{OUT}/x{i}.out", "x").write(gx.stdout + gx.stderr)
    check(f"{name}: refused, no FINAL", gx.returncode != 0 and not os.path.exists(f"{rr}/W/prereg_t105/pw_s3_t105_FINAL.json"))
print(f"fails {len(fails)}")
print("TEST GEN V6: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
