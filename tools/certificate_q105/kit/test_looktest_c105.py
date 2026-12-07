"""REDACTED_NAME desk (written by successor REDACTED_NAME): test of the C-LOOKTEST harness kit/looktest_c105.py on a small TEST frames
design (the kit TEST's design, written here; TEST values): the kit's look program must give LOOKTEST 6/6 ok with --extra
(merge + an_cert --kit-log agree); two planted defects in copies of look_c105.py must each make the harness FAIL:
M1 accepts at k <= c_j + 1 on a complete prefix (scenario F must catch it; the curtailed path hides it in B); M2 has no
curtailed decisions (B's first decision is not curtailed, D's and E's fails come late).
usage: test_looktest_c105.py KIT_DIR OUT_DIR    (OUT_DIR must not exist; the only folder written)"""
import json, os, shutil, subprocess, sys

KIT, OUT = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
assert OUT.startswith("REDACTED_PATH/cert105/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY = sys.executable
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "looktest_c105.py")
T = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
lk = {t: [{"j": j + 1, "n": n, "chunks": n // 4, "c": c} for j, (n, c) in
          enumerate(([64, 2], [96, 5], [128, 8]) if t == "bulk" else ([32, 1], [48, 3], [64, 5]))] for t in T}
d = {"name": "TEST-NOT-A-REGISTRATION", "kind": "frames", "q": 0.105, "L": 8, "R": 11, "Rm": 11, "mband": 12, "chunk": 4,
     "threads": 3, "engine": "code_r2", "file_prefix": "t105", "seed_base": 9797800000, "seed_step_type": 10000,
     "cap_gb": 100, "types": T, "frames": {"bulk": 32, "L": 16, "R": 16}, "memory_max_gb": {"bulk": 1, "L": 1, "R": 1},
     "looks": lk, "n_max": {t: lk[t][-1]["n"] for t in T}, "n": {t: lk[t][-1]["n"] for t in T}, "levels": "TEST",
     "eps_star": {t: 0.05 if t == "bulk" else 0.1 for t in T}, "alpha_type": 1e-9, "alpha_look": 1e-9 / 3,
     "test_thresholds": True}
fp = f"{OUT}/design.json"
json.dump(d, open(fp, "x"), indent=1)
fails = []


def run(name, kit, extra):
    r = subprocess.run([PY, "-I", "-B", H, fp, kit, f"{OUT}/{name}", "--stages", "4"] + (["--extra"] if extra else []),
                       capture_output=True, text=True)
    open(f"{OUT}/{name}.out", "x").write(r.stdout + r.stderr)
    return r.returncode, r.stdout


rc, so = run("good", KIT, True)
ok = rc == 0 and "LOOKTEST 6/6 ok" in so
print(("PASS" if ok else "FAIL") + " G the kit's look program: LOOKTEST 6/6 ok with --extra")
fails += [] if ok else ["G"]
src = open(f"{KIT}/look_c105.py").read()
muts = {"M1": ('d = "accept" if k <= c else', 'd = "accept" if k <= c + 1 else'), "M2": ("elif k > c:", "elif False:")}
for m, (a, b) in muts.items():
    assert src.count(a) == 1, ("mutation anchor", m)
    kd = f"{OUT}/kit_{m}"
    os.makedirs(kd)
    for f in ("make_c105_jobs.py", "merge_c105.py", "an_cert_c105.py"):
        shutil.copy2(f"{KIT}/{f}", f"{kd}/{f}")
    open(f"{kd}/look_c105.py", "x").write(src.replace(a, b))
    rc, so = run(m, kd, False)
    ok = rc != 0 and "LOOKTEST 6/6 ok" not in so
    print(("PASS" if ok else "FAIL") + f" {m} a planted look defect makes the harness FAIL ({so.strip().splitlines()[-1][:60] if so.strip() else rc})")
    fails += [] if ok else [m]
print("TEST LOOKTEST HARNESS: " + ("PASS" if not fails else "FAIL " + " ".join(fails)))
sys.exit(1 if fails else 0)
