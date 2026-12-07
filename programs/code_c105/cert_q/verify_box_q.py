"""Pre-launch gate of the q = .102 certificate on a box (copy of REDACTED_NAME cert_h/verify_box_h.py for this registration):
(0) the registration file's sha256 equals argument 5 (prereg_q103/FINAL_SHA256); (1) sha256 of every registered box
file (registration "box_files": key -> [main source, box path]) equals the registration's; (2) the platform record
matches prereg_q103/platform_mainvm.json on CPU model, python sha, numpy/scipy/pymatching versions, OpenBLAS core, numpy
dispatch targets and the sha256 of the numpy/scipy/pymatching shared libraries; under ENG code_r2 also the code_r2
record (platform_record_r2.py: engine libraries loaded) against prereg_q103/platform_r2_mainvm.json, including
libpmp.so and libndkw_skew3r.so; (3) V1 canaries: RESDIR/v1r_box<B>.txt (v1_replay_r.py 0.102 8 15 15 16 60 777) and the
same through the engine (nd_kw_c: RESDIR/v1rc_box<B>.txt via vrun_c.py T, registered sha = the direct one; code_r2:
RESDIR/v1r2_box<B>.txt via vrun_r2.py T, its own registered sha); OPENBLAS_CORETYPE pinned.  Exit 0 only if all pass.
usage: verify_box_q.py prereg.json platform_box.json RESDIR B expected_prereg_sha256 ENG [platform_r2_box.json]"""
import sys, json, hashlib, os
base = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
reg = json.load(open(sys.argv[1]))
resdir, B, fsha, eng = sys.argv[3], sys.argv[4], sys.argv[5].strip(), sys.argv[6]
sha = lambda p: hashlib.sha256(open(p, "rb").read()).hexdigest()
LIBS = ("openblas", "_umath_linalg", "_multiarray_umath", "_cpp_pymatching", "_flapack", "_fblas", "_superlu")
ok = True
hp = sha(sys.argv[1])
if hp != fsha:
    ok = False; print("PREREG SHA MISMATCH", hp[:16], fsha[:16])
if eng not in reg["engines"]:
    ok = False; print("ENGINE NOT REGISTERED", eng)
for k, (src, dst) in reg["box_files"].items():
    h = sha(dst) if os.path.exists(dst) else "missing"
    if reg["sha256"].get(k) != h:
        ok = False; print("SHA MISMATCH", k, h[:16], (reg["sha256"].get(k) or "")[:16])


def platform_ok(platf, reff, libs):
    plat, ref, good = json.load(open(platf)), json.load(open(reff)), True
    for k in ("cpu_model", "python_sha256", "numpy", "scipy", "pymatching", "openblas_core", "numpy_dispatch_targets"):
        if plat.get(k) != ref.get(k):
            good = False; print("PLATFORM MISMATCH", os.path.basename(reff), k, plat.get(k), ref.get(k))
    hb = {os.path.basename(p): v for p, v in plat["libs_sha256"].items()}
    for lib, h in ref["libs_sha256"].items():
        if any(s in lib for s in libs) and hb.get(os.path.basename(lib)) != h:
            good = False; print("LIB MISMATCH", os.path.basename(reff), os.path.basename(lib))
    if plat.get("env", {}).get("OPENBLAS_CORETYPE") != "REDACTED_BLAS_KERNEL":
        good = False; print("OPENBLAS_CORETYPE not pinned", os.path.basename(platf))
    return good


ok &= platform_ok(sys.argv[2], os.path.join(base, "prereg_q103", "platform_mainvm.json"), LIBS)
canaries = [("v1_replay_r.py", f"{resdir}/v1r_box{B}.txt")]
if eng == "nd_kw_c":
    canaries.append(("v1_replay_r.py", f"{resdir}/v1rc_box{B}.txt"))
else:
    if len(sys.argv) < 8:
        ok = False; print("code_r2 needs the code_r2 platform record")
    else:
        ok &= platform_ok(sys.argv[7], os.path.join(base, "prereg_q103", "platform_r2_mainvm.json"), LIBS + ("libpmp", "libndkw_skew3r"))
    canaries.append(("v1_replay_r.py@code_r2", f"{resdir}/v1r2_box{B}.txt"))
for name, p in canaries:
    h = sha(p) if os.path.exists(p) else "missing"
    if h != reg["canary_sha256"].get(name):
        ok = False; print("V1 CANARY MISMATCH", p, h[:16])
print("GATE PASS" if ok else "GATE FAIL")
sys.exit(0 if ok else 3)
