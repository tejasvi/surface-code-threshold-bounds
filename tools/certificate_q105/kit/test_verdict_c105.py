"""REDACTED_NAME desk (written by successor REDACTED_NAME): test of kit/verdict_c105.py (part 1: C-KITTEST, C-LOOKTEST, C-SEED, C-FREEZE),
kit/look_design_c105.py and ops/seed_draw_c105.py on REDACTED_NAME, with TEST manifests and TEST OTS stand-ins written here (the OTS
stand-in carries the version-1 header and the manifest's digest; no calendar). Inputs from this desk's earlier runs:
w2runs/tkt_2 (KITTEST 8/8), w2runs/tlr_all2 (LOOKTEST 6/6 on the tg4_3 TEST FINAL) and tg4_3's planted decision output.
Each gate: one PASS case and planted FAIL cases (a failed step, a manifest sha, another snapshot; a changed c_j, a failed
scenario; a seed inside C2's block, a record not ending in seed_base; an OTS proof of another file, a Lean value the REG does
not cite, a C-LEAN line without tokens). Also the pipeline decide -> look_design -> looktest -> C-LOOKTEST.
usage: test_verdict_c105.py OUT_DIR     (OUT_DIR must not exist; the only folder written)"""
import hashlib, json, os, shutil, subprocess, sys

MB = "REDACTED_PATH/cert105"
OUT = os.path.abspath(sys.argv[1])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY = sys.executable
V, KIT, RN = f"{MB}/kit/verdict_c105.py", f"{MB}/kit/c105_q", f"{MB}/w2runs"
SS = f"{MB}/code_c2/SHA256SUMS"
DEC = f"{RN}/tg4_3/run_ok/decide.txt"
FINAL = f"{RN}/tg4_3/run_ok/W/prereg_t105/pw_s3_t105_FINAL.json"
MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
fails, n = [], 0


def w(rel, text):
    p = f"{OUT}/{rel}"
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "x") as f:
        f.write(text)
    return p


def ots(p, of=None):
    with open(p + ".ots", "xb") as f:
        f.write(MAGIC + b"\x01\x08" + bytes.fromhex(sha(of or p)) + b"\x00" * 8)


def man(rel, paths):
    return w(rel, "".join(f"{sha(p)}  {p}\n" for p in paths))


def vrun(name, gate, *args, want):
    global n
    n += 1
    od = f"{OUT}/v_{name}"
    r = subprocess.run([PY, "-I", "-B", V, gate, od] + list(args), capture_output=True, text=True)
    line = open(f"{od}/{gate}.txt").readline().strip() if os.path.isfile(f"{od}/{gate}.txt") else r.stderr.strip()[-200:]
    ok = (r.returncode == 0 and line.startswith(f"PASS {gate} ")) if want == "PASS" else (r.returncode == 3 and line.startswith(f"FAIL {gate} "))
    print(("PASS " if ok else "FAIL ") + f"{name}: want {want}, got: {line[:150]}")
    if not ok:
        fails.append(name)


progs = [f"{MB}/kit/kittest_c105.sh", f"{MB}/kit/looktest_c105.py"] + [f"{KIT}/{f}.py" for f in
                                                                          ("make_c105_jobs", "assign_c105", "look_c105", "merge_c105", "an_cert_c105")]
KM = man("kman/SHA256SUMS_TEST_kit.txt", progs)
ots(KM)
# C-KITTEST
SUMK = f"{RN}/tkt_2/KITTEST_SUMMARY.txt"
vrun("K1", "C-KITTEST", SUMK, SS, KM, want="PASS")
vrun("K2 a failed step", "C-KITTEST", w("k2.txt", open(SUMK).read().replace("keeper\t0\tok", "keeper\t1\tFAIL")), SS, KM, want="FAIL")
km_bad = w("kman/bad.txt", open(KM).read().replace(sha(f"{KIT}/look_c105.py"), "0" * 64))
vrun("K3 a manifest sha", "C-KITTEST", SUMK, SS, km_bad, want="FAIL")
vrun("K4 another snapshot", "C-KITTEST", SUMK, f"{MB}/kit_manifest_c2/SHA256SUMS_c2_kit.txt", KM, want="FAIL")
# C-LOOKTEST
SUML = f"{RN}/tlr_all2/LOOKTEST_SUMMARY.txt"
vrun("L1", "C-LOOKTEST", SUML, FINAL, DEC, SS, KM, want="PASS")
vrun("L2 a changed c_j", "C-LOOKTEST", SUML, FINAL, w("dec_c.txt", open(DEC).read().replace("c [1, 7, 14]", "c [1, 7, 15]")), SS, KM, want="FAIL")
vrun("L3 a failed scenario", "C-LOOKTEST", w("l3.txt", open(SUML).read().replace("F\tok\t", "F\tFAIL\t")), FINAL, DEC, SS, KM, want="FAIL")
env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
dz = f"{OUT}/look_design.json"
r1 = subprocess.run([PY, "-I", "-B", f"{MB}/kit/look_design_c105.py", DEC, dz], capture_output=True, text=True, env=env)
r2 = subprocess.run([PY, "-I", "-B", f"{MB}/kit/looktest_c105.py", dz, KIT, f"{OUT}/lt"], capture_output=True, text=True, env=env)
open(f"{OUT}/pipeline.out", "x").write(r1.stdout + r1.stderr + r2.stdout + r2.stderr)
D, F = json.load(open(dz)), json.load(open(FINAL))
n += 1
ok = r1.returncode == 0 and r2.returncode == 0 and all(D[k] == F[k] for k in ("L", "R", "looks", "n_max", "frames", "eps_star", "levels"))
print(("PASS " if ok else "FAIL ") + "P1 look_design: the decision output's design equals gen v4's FINAL design; looktest 6/6 on it")
fails += [] if ok else ["P1"]
vrun("P2 the pipeline decide -> look_design -> looktest", "C-LOOKTEST", f"{OUT}/lt/LOOKTEST_SUMMARY.txt", dz, DEC, SS, KM, want="PASS")
# C-SEED
rec = f"{OUT}/seed_record_TEST.json"
r = subprocess.run([PY, "-I", "-B", f"{MB}/ops/seed_draw_c105.py", rec], capture_output=True, text=True)
open(f"{OUT}/seed_draw.out", "x").write(r.stdout + r.stderr)
vrun("S1", "C-SEED", rec, DEC, want="PASS")
R = json.load(open(rec))
R2 = dict(R, seed_base=9_950_000_007, draws=[{"value": 9_950_000_007, "overlaps": []}])
vrun("S2 a seed inside C2's block", "C-SEED", w("s2.json", json.dumps(R2)), DEC, want="FAIL")
R3 = dict(R, draws=R["draws"] + [{"value": R["seed_base"] + 1000, "overlaps": []}])
vrun("S3 a record not ending in seed_base", "C-SEED", w("s3.json", json.dumps(R3)), DEC, want="FAIL")
# C-FREEZE
regt = w("reg/REG_q105_v9.md", "# TEST REG text\nSource: QECML/TwoD/STQ105m.lean theorem stq105_bound at commit e3693f6TEST\n")
RM = man("reg/SHA256SUMS_TEST_reg.txt", [regt, DEC])
ots(RM)
cl = w("C-LEAN.txt", "PASS C-LEAN commit=e3693f6TEST theorem_b=stq105_bound audit=ok replay=ok\n")
vrun("F1", "C-FREEZE", RM, KM, cl, want="PASS")
RMb = man("reg2/SHA256SUMS_TEST_reg.txt", [regt, DEC])
ots(RMb, of=KM)
vrun("F2 an OTS proof of another file", "C-FREEZE", RMb, KM, cl, want="FAIL")
vrun("F3 a Lean value the REG does not cite", "C-FREEZE", RM, KM, w("cl3.txt", "PASS C-LEAN commit=ffffffff theorem_b=stq105_bound\n"), want="FAIL")
vrun("F4 a C-LEAN line without tokens", "C-FREEZE", RM, KM, w("cl4.txt", "PASS C-LEAN confirmed\n"), want="FAIL")
print(f"checks {n}, fails {len(fails)}")
print("TEST VERDICT C105 REDACTED_LABEL: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
