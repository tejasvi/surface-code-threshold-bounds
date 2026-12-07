"""test_verdict_c105_v7.py = test_verdict_c105_v6.py (REDACTED_SHA) for kit/verdict_c105_v7.py (v6 with kittest_c105_v3.sh; REDACTED_NAME
desk, written by successor REDACTED_NAME): D1 compares v7 with v5 (v7's text equals v5's but the docstring head and the two gate
branches); K1-K4 and L1-L3 as in v6, the 7 C-KITTEST programs now with kittest_c105_v3.sh. The v6 text follows.
test_verdict_c105_v6.py (REDACTED_NAME desk, written by successor REDACTED_NAME): test of kit/verdict_c105_v6.py's C-KITTEST and C-LOOKTEST
forms (v6 = v5 + the dealing-order kit: kittest_c105_v2.sh's 9 steps, looktest_c105_v2.py's scenarios A-G). Checks:
  D1 v6's text equals v5's but the docstring head and the two gate branches (every other gate is v5's)
  K1 C-KITTEST PASS on a kittest v2 summary (the snapshot line, the 7 programs' #file lines at KIT_MANIFEST's sha256, the 9
     steps ok): "steps=9 ok=9"   K2 the v1 step list (no rehome): FAIL   K3 one step rc 1: FAIL
  K4 the v2 kit manifest (look_c105.py, an_cert_c105.py, kittest_c105.sh): FAIL
  L1 C-LOOKTEST PASS on looktest_c105_v2.py's summary of the registered design (look_design_c105.py on the decide output,
     made in OUT_DIR): "scenarios=7 ok=7"   L2 that summary without its G row: FAIL   L3 its G row marked FAIL: FAIL
usage: test_verdict_c105_v7.py OUT_DIR KIT_MANIFEST DECIDE_OUT   (KIT_MANIFEST: a v3-form manifest listing the v2 programs;
  OUT_DIR must not exist and is the only folder written)"""
import hashlib, os, re, subprocess, sys

MB = "REDACTED_PATH/cert105"
OUT, KMAN, DEC = (os.path.abspath(x) for x in sys.argv[1:4])
assert OUT.startswith(MB + "/") and not os.path.exists(OUT)
os.makedirs(OUT)
PY = sys.executable
V5, V6 = f"{MB}/kit/verdict_c105_v5.py", f"{MB}/kit/verdict_c105_v7.py"
SS = f"{MB}/code_c105/SHA256SUMS"
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
fails = []


def check(name, ok):
    print(("PASS " if ok else "FAIL ") + name)
    fails.extend([] if ok else [name])


def body(p):
    s = open(p).read()
    s = s[s.index('"""', 3) + 3:]
    a, b = s.index('if gate == "C-KITTEST":'), s.index('if gate == "C-SEED":')
    return s[:a] + s[b:]


check("D1 v7 = v5 but the docstring head and the C-KITTEST / C-LOOKTEST branches", body(V5) == body(V6))


def verdict(name, *args):
    o = f"{OUT}/{name}"
    os.makedirs(o)
    r = subprocess.run([PY, "-I", "-B", V6, args[0], o] + list(args[1:]), capture_output=True, text=True)
    line = open(f"{o}/{args[0]}.txt").read().strip() if os.path.exists(f"{o}/{args[0]}.txt") else ""
    return r.returncode, line


km = {}
for l in open(KMAN):
    if l.strip():
        h, p = l.split(None, 1)
        km[p.strip()] = h
need = [p for p in km if re.search(r"/(kittest_c105_v3\.sh|looktest_c105_v2\.py|c105_q/(make_c105_jobs|assign_c105|look_c105_v2|"
                                   r"merge_c105|an_cert_c105_v2)\.py)$", p)]
STEPS = ["frames", "queue", "flow", "rehome", "merge", "an_cert", "looks", "gen", "keeper"]


def summary(name, steps, rcs=None):
    rcs = rcs or {}
    p = f"{OUT}/{name}.txt"
    with open(p, "x") as g:
        g.write(f"#snapshot sha256={sha(SS)}\n" + "".join(f"#file sha256={km[x]} {x}\n" for x in need))
        for s in steps:
            rc = rcs.get(s, 0)
            g.write(f"{s}\t{rc}\t{'ok' if rc == 0 else 'FAIL'}\n")
        nok = sum(1 for s in steps if rcs.get(s, 0) == 0)
        g.write(f"KITTEST {nok}/{len(steps)} ok\n")
    return p


rc, line = verdict("k1", "C-KITTEST", summary("sum_k1", STEPS), SS, KMAN)
check(f"K1 C-KITTEST PASS steps=9 ok=9 ({line[:90]})", len(need) == 7 and rc == 0 and line.startswith(f"PASS C-KITTEST kit={sha(SS)[:8]} steps=9 ok=9 "))
rc, line = verdict("k2", "C-KITTEST", summary("sum_k2", [s for s in STEPS if s != "rehome"]), SS, KMAN)
check("K2 the v1 step list: FAIL", rc == 3 and line.startswith("FAIL C-KITTEST"))
rc, line = verdict("k3", "C-KITTEST", summary("sum_k3", STEPS, {"flow": 1}), SS, KMAN)
check("K3 a step rc 1: FAIL", rc == 3 and line.startswith("FAIL C-KITTEST"))
rc, line = verdict("k4", "C-KITTEST", f"{OUT}/sum_k1.txt", SS, f"{MB}/kit_manifest_c105/SHA256SUMS_c105_kit_v2.txt")
check("K4 the v2 kit manifest: FAIL", rc == 3 and line.startswith("FAIL C-KITTEST"))
r = subprocess.run([PY, "-I", "-B", f"{MB}/kit/look_design_c105.py", DEC, f"{OUT}/design.json"], capture_output=True, text=True)
r = subprocess.run([PY, "-I", "-B", f"{MB}/kit/looktest_c105_v2.py", f"{OUT}/design.json", f"{MB}/kit/c105_q", f"{OUT}/lt"],
                   capture_output=True, text=True)
open(f"{OUT}/lt.out", "x").write(r.stdout + r.stderr)
S = f"{OUT}/lt/LOOKTEST_SUMMARY.txt"
rc, line = verdict("l1", "C-LOOKTEST", S, f"{OUT}/design.json", DEC, SS, KMAN)
check(f"L1 C-LOOKTEST PASS scenarios=7 ok=7 ({line[:120]})", rc == 0 and line.startswith("PASS C-LOOKTEST ") and line.endswith(" scenarios=7 ok=7"))
rows = open(S).read().split("\n")[:-1] if os.path.exists(S) else []
open(f"{OUT}/sum_l2.txt", "x").write("".join(l + "\n" for l in rows if not l.startswith("G\t")))
rc, line = verdict("l2", "C-LOOKTEST", f"{OUT}/sum_l2.txt", f"{OUT}/design.json", DEC, SS, KMAN)
check("L2 no G row: FAIL", rc == 3 and line.startswith("FAIL C-LOOKTEST"))
open(f"{OUT}/sum_l3.txt", "x").write("".join((l.replace("\tok\t", "\tFAIL\t", 1) if l.startswith("G\t") else l) + "\n" for l in rows))
rc, line = verdict("l3", "C-LOOKTEST", f"{OUT}/sum_l3.txt", f"{OUT}/design.json", DEC, SS, KMAN)
check("L3 G marked FAIL: FAIL", rc == 3 and line.startswith("FAIL C-LOOKTEST"))
print(f"fails {len(fails)}")
print("TEST VERDICT V7: " + ("PASS" if not fails else "FAIL " + "; ".join(fails)))
sys.exit(1 if fails else 0)
