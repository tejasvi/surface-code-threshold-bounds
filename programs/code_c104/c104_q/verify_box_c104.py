"""Pre-launch file check of the q = .104 certificate on a box (the Stage 2 s2_q/verify_box_s2.py at the one registered
point; the platform and canary checks are the box-scope launch gates C-PLAT and C-CAN, c104_q/box_gates_c104.py):
(0) the FINAL's sha256 equals argument 2 (prereg_c104/DESIGN_SHA256); (1) the sha256 of every registered box file
(FINAL "box_files": key -> [main source, box path]) equals the FINAL's; (2) the FINAL's memory_max_gb, in type order,
equals the memorymax list of the frozen C-G6@<L> verdict line (prereg_c104/gates/C-G6@<L>.txt, a box file; REG_q104
Sec. 3: "MemoryMax and jobs per box from C-G6@L"), and the engine is code_r2.  Exit 0 only if all pass.
usage: verify_box_c104.py FINAL_JSON expected_final_sha256"""
import sys, json, hashlib, os, re

reg = json.load(open(sys.argv[1]))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
ok = True
hp = sha(sys.argv[1])
if hp != sys.argv[2].strip():
    ok = False; print("FINAL SHA MISMATCH", hp[:16], sys.argv[2].strip()[:16])
for k, (src, dst) in reg["box_files"].items():
    h = sha(dst) if os.path.exists(dst) else "missing"
    if reg["sha256"].get(k) != h:
        ok = False; print("SHA MISMATCH", k, h[:16], (reg["sha256"].get(k) or "")[:16])
gd = os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])), "gates")
L = int(reg["L"])
g6 = os.path.join(gd, f"C-G6@{L}.txt")
m = re.search(r" memorymax=(\d+(?:,\d+)*)$", open(g6).readline().rstrip("\n")) if os.path.isfile(g6) else None
want = [int(reg["memory_max_gb"][t]) for t in reg["types"]]
if not m or [int(x) for x in m.group(1).split(",")] != want:
    ok = False; print(f"MEMORYMAX differs from the C-G6@{L} verdict", want, m.group(1) if m else None)
if reg.get("engine") != "code_r2":
    ok = False; print("ENGINE", reg.get("engine"))
print("FILES PASS" if ok else "FILES FAIL")
sys.exit(0 if ok else 3)
