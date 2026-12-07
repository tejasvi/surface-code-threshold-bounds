"""Pre-launch file check of a q = .105 kit registration on a box (REDACTED_NAME; the margin study's m103_q/verify_box_m103.py with
MemoryMax per job key instead of per L): (0) the FINAL's sha256 equals argument 2 (PKG/DESIGN_SHA256); (1) the sha256 of
every registered box file (FINAL "box_files": key -> [main source, box path]) equals the FINAL's; (2) for every key of the
FINAL's "memory_gates" (a type in the characterization, a job kind in the certificate), memory_max_gb[key] equals the
memorymax of that key's frozen G6 verdict line (PKG/<memory_gates[key]>, a box file); (3) the engine tag is the FINAL's
expected tag "engine" and the driver one of thr_driver.py / cert_driver.py. Exit 0 only if all pass.
usage: verify_box_c105.py FINAL_JSON expected_final_sha256"""
import sys, json, hashlib, os, re

reg = json.load(open(sys.argv[1]))
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()  # noqa: E731
ok = True
hp = sha(sys.argv[1])
if hp != sys.argv[2].strip():
    ok = False; print("FINAL SHA MISMATCH", hp[:16], sys.argv[2].strip()[:16])
for k, (src, dst) in reg["box_files"].items():
    h = sha(dst) if os.path.exists(dst) else "missing"
    if reg["sha256"].get(k) != h:
        ok = False; print("SHA MISMATCH", k, h[:16], (reg["sha256"].get(k) or "")[:16])
pkg = os.path.dirname(os.path.abspath(sys.argv[1]))
for key, gfile in sorted(reg["memory_gates"].items()):
    g6 = os.path.join(pkg, gfile)
    m = re.search(r" memorymax=(\d+)$", open(g6).readline().rstrip("\n")) if os.path.isfile(g6) else None
    want = int(reg["memory_max_gb"][key])
    if not m or int(m.group(1)) != want:
        ok = False; print(f"MEMORYMAX of {key} differs from its G6 verdict {gfile}", want, m.group(1) if m else None)
if not reg.get("engine") or reg.get("driver") not in ("thr_driver.py", "cert_driver.py"):
    ok = False; print("ENGINE / DRIVER", reg.get("engine"), reg.get("driver"))
print("FILES PASS" if ok else "FILES FAIL")
sys.exit(0 if ok else 3)
