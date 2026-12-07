# test_verdict_c105_v5.py = test_verdict_c105_v4.py aimed at kit/verdict_c105_v5.py (rows 5, 8, 9 must be unchanged in v5). REDACTED_NAME desk,
# written by successor REDACTED_NAME.
"""REDACTED_NAME desk (written by successor REDACTED_NAME): test of kit/verdict_c105_v4.py's rows 5, 8, 9 (REDACTED_NAME's final forms) on the gate
kit dry run's outputs (w2runs/tgk_1/box/gs105/run_keqA, run_keqB, run_v6: real engine runs at L 8 on the snapshot code_c105),
PIN_SUMS = the final pin's tree_k10pin.SHA256SUMS: each PASS line must fullmatch REDACTED_NAME's regex (L 8, R 11, MBAND 12,
PIN_TREE8 = that manifest's sha8). Planted: another snapshot's list (C-KEQ FAIL), k8f's manifest as the pin (C-V6 FAIL), one
K 1 record changed (C-KEQ FAIL); and a part-1 smoke (C-SEED PASS on the earlier TEST record).
usage: test_verdict_c105_v4.py OUT_DIR     (OUT_DIR must not exist; the only folder written)"""
import hashlib, json, os, re, shutil, subprocess, sys

MB = "REDACTED_PATH/cert105"
SUB = "REDACTED_PATH"
OUT = os.path.abspath(sys.argv[1])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY, V = sys.executable, f"{MB}/kit/verdict_c105_v5.py"
B = f"{MB}/w2runs/tgk_1/box/gs105"
PIN = f"{SUB}/REDACTED_NAME/A/REDACTED_NAME_REDACTED_LABEL/pin_k10/tree_k10pin.SHA256SUMS"
SNAP = f"{B}/kit/snap/SHA256SUMS"
P8 = hashlib.sha256(open(PIN, "rb").read()).hexdigest()[:8]
RX = {"C-KEQ@8": r"^PASS C-KEQ@8 q=0\.105 L=8 R=11 Rm=11 mband=12 eng=code_r2 pin=" + P8 + r" K=3,1 lines=21 boxes=2 hash=([0-9a-f]{16}) single=\1$",
      "C-V1F@8": r"^PASS C-V1F@8 q=0\.105 L=8 R=11 Rm=11 mband=12 eng=code_r2 pin=" + P8 + r" lines=21 boxes=2 boxA=([0-9a-f]{16}) boxB=\1 base=([0-9a-f]{16}|none)$",
      "C-V6@8": r"^PASS C-V6@8 q=0\.105 L=8 R=11 Rm=11 mband=12 eng=code_r2 pin=" + P8 + r" samples=21 mismatches=0$"}
fails, n = [], 0


def run(name, gate, *args):
    od = f"{OUT}/v_{name}"
    r = subprocess.run([PY, "-I", "-B", V, gate, od] + [str(x) for x in args], capture_output=True, text=True)
    p = f"{od}/{gate}.txt"
    return r.returncode, (open(p).readline().rstrip("\n") if os.path.isfile(p) else (r.stdout + r.stderr)[-150:])


def check(name, ok, line):
    global n
    n += 1
    print(("PASS " if ok else "FAIL ") + f"{name}: {line[:170]}")
    fails.extend([] if ok else [name])


for g, args in (("C-KEQ@8", (8, 9480000000, f"{B}/run_keqA", f"{B}/run_keqB", PIN, SNAP)), ("C-V1F@8", (8, f"{B}/run_keqA", f"{B}/run_keqB", PIN, SNAP)),
                ("C-V6@8", (8, f"{B}/run_v6", PIN, SNAP))):
    rc, line = run(g.split("@")[0] + "_ok", g, *args)
    check(f"{g} PASS and its line fullmatches REDACTED_NAME's regex", rc == 0 and re.fullmatch(RX[g], line) is not None, line)
rc, line = run("keq_othersnap", "C-KEQ@8", 8, 9480000000, f"{B}/run_keqA", f"{B}/run_keqB", PIN, f"{MB}/code_c2/SHA256SUMS")
check("another snapshot's list: C-KEQ FAIL", rc == 3 and line.startswith("FAIL C-KEQ@8 "), line)
rc, line = run("v6_k8fpin", "C-V6@8", 8, f"{B}/run_v6", f"{SUB}/REDACTED_NAME/kopt/k8/tree_selinv_k8f.SHA256SUMS", SNAP)
check("k8f's manifest as the pin: C-V6 FAIL", rc == 3 and line.startswith("FAIL C-V6@8 "), line)
bad = f"{OUT}/run_keqB_bad"
shutil.copytree(f"{B}/run_keqB", bad)
p = f"{bad}/out/cd1-L1.jsonl"
rs = [json.loads(l) for l in open(p)]
rs[2]["flag"] = not rs[2]["flag"]
open(p, "w").write("".join(json.dumps(r) + "\n" for r in rs))
rc, line = run("keq_changed", "C-KEQ@8", 8, 9480000000, f"{B}/run_keqA", bad, PIN, SNAP)
check("one K 1 record changed: C-KEQ FAIL", rc == 3 and line.startswith("FAIL C-KEQ@8 "), line)
rc, line = run("seed", "C-SEED", f"{MB}/w2runs/tv1_1/seed_record_TEST.json", f"{MB}/w2runs/tg4_3/run_ok/decide.txt")
check("part 1 under v4: C-SEED PASS", rc == 0 and line.startswith("PASS C-SEED "), line)
print(f"checks {n}, fails {len(fails)}")
print("TEST VERDICT C105 V5: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
