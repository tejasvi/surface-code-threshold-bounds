"""REDACTED_NAME desk (written by successor REDACTED_NAME): test of kit/gen_c105_final_v5.py (v4 + the look design) in TEST mode on the M3c
sample inputs (REDACTED_NAME's own M3c DECISION line, as w2runs/make_m3c_sample.py builds them; TEST values only), with
RUN/look_design.json made by kit/look_design_c105.py from the same decision output. Checks:
  V1 v5 exits 0; the FINAL records "look_design" {file reg/look_design.json, sha256 of the JSON}; the copy in reg/ and the
     freeze list hold it
  V2 the v5 FINAL equals the v4 FINAL on the same inputs on every key but drafted, generator and look_design (v5 = v4 + it)
  X1 a look design with one c_j changed: refused, no FINAL     X2 the look design of the other level set (M3c-off): refused
  X3 no look design: refused
usage: test_gen_c105_v5.py OUT_DIR     (OUT_DIR must not exist; the only folder written)"""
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


def make_run(run, decide_text):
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
    w("halt_test.json", json.dumps({"price": C2F["halt"]["price"], "margin_usd": 50, "worst_usd": 3000, "spent_usd": 100,
                                    "[internal cost accounting omitted]": 0, "[internal cost accounting omitted]": 13000, "[internal cost accounting omitted]": {"[internal cost accounting omitted]": 3600,
                                    "tokens_warn_s": 8100, "tokens_age_s": 16200, "tokens_launch_s": 1800}}) + "\n")


def look(decide_path, out):
    return subprocess.run([PY, "-I", "-B", f"{MB}/kit/look_design_c105.py", decide_path, out], capture_output=True, text=True, env=env)


def gen(ver, run):
    return subprocess.run([PY, "-I", "-B", f"{MB}/kit/gen_c105_final_{ver}.py", "t105", "--test", run], capture_output=True, text=True, env=env)


DT = "inputs: TEST\nC2 counts: TEST\n" + LV_M3C + "\n" + LV_OFF + "\n" + DEC_O + "\n" + DEC_B + "\n"
run = f"{OUT}/v5"
make_run(run, DT)
look(f"{run}/decide.txt", f"{run}/look_design.json")
g5 = gen("v5", run)
open(f"{OUT}/v5.out", "x").write(g5.stdout + g5.stderr)
fp = f"{run}/W/prereg_t105/pw_s3_t105_FINAL.json"
F5 = json.load(open(fp)) if os.path.isfile(fp) else {}
fl = {l.split()[1]: l.split()[0] for l in open(f"{run}/W/prereg_t105/ots_freeze/SHA256SUMS") if l.strip()} if F5 else {}
check("V1 v5 exits 0; FINAL look_design = reg/look_design.json at its sha256; the copy and the freeze list hold it",
      g5.returncode == 0 and F5.get("look_design") == {"file": "reg/look_design.json", "sha256": sha(f"{run}/look_design.json")}
      and sha(f"{run}/W/prereg_t105/reg/look_design.json") == sha(f"{run}/look_design.json") and "reg/look_design.json" in fl)
run4 = f"{OUT}/v4"
make_run(run4, DT)
g4 = gen("v4", run4)
F4 = json.load(open(f"{run4}/W/prereg_t105/pw_s3_t105_FINAL.json")) if g4.returncode == 0 else {}
strip = lambda d: {k: v for k, v in d.items() if k not in ("drafted", "generator", "look_design")}  # noqa: E731
same = F4 and F5 and json.dumps(strip(F4), sort_keys=True).replace(run4, "RUN") == json.dumps(strip(F5), sort_keys=True).replace(run, "RUN")
check("V2 the v5 FINAL equals the v4 FINAL on every key but drafted, generator and look_design", bool(same))
for i, (name, how) in enumerate((("X1 a look design with one c_j changed", "c"), ("X2 the M3c-off look design", "off"),
                                 ("X3 no look design", "none"))):
    rr = f"{OUT}/x{i}"
    make_run(rr, DT)
    if how == "c":
        look(f"{rr}/decide.txt", f"{rr}/ld0.json")
        d = json.load(open(f"{rr}/ld0.json"))
        d["looks"]["L0"][0]["c"] = 5
        json.dump(d, open(f"{rr}/look_design.json", "x"))
    elif how == "off":
        open(f"{rr}/dec_off.txt", "x").write("inputs: TEST\n" + LV_OFF + "\n" + DEC_O.replace("L = 658", "L = 650").replace("M3c-off", "M3c") + "\n" + DEC_OFF_B + "\n")
        look(f"{rr}/dec_off.txt", f"{rr}/look_design.json")
    gx = gen("v5", rr)
    open(f"{OUT}/x{i}.out", "x").write(gx.stdout + gx.stderr)
    check(f"{name}: refused, no FINAL", gx.returncode != 0 and not os.path.exists(f"{rr}/W/prereg_t105/pw_s3_t105_FINAL.json"))
print(f"fails {len(fails)}")
print("TEST GEN V5: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
