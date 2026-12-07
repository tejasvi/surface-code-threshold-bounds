"""Platform record for code_r2 (rule v3 R1; PREREG_PW_S3_TEMPLATE_v1 Sec 3): platform_record.py with code_r2's engine
active (r2fast.activate(trim=True), so libndkw_skew3r.so and libpmp.so are loaded) and one S3pR sample decoded at
(L, R) = (8, 11), q = .102, plus the GCE machine type and instance name from the metadata server.
python platform_record_r2.py out.json"""
import sys, os, json, hashlib, platform, urllib.request
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np, scipy, pymatching
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import r2fast
r2fast.activate(trim=True)
from post3r import S3pR


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def meta(key):
    try:
        rq = urllib.request.Request("REDACTED_METADATA_URL" + key,
                                    headers={"Metadata-Flavor": "REDACTED_VENDOR"})
        return urllib.request.urlopen(rq, timeout=3).read().decode().rsplit("/", 1)[-1]
    except Exception as e:
        return f"? {type(e).__name__}"


P = S3pR(8, 11, 11, 12, 0.102)
rng = np.random.default_rng(1)
E = P.sample_errors(rng, 0.102)
P.committed_pw(E, P.syndrome(E))
libs = set()
for line in open("/proc/self/maps"):
    parts = line.split()
    if len(parts) >= 6 and parts[5].startswith("/") and (".so" in parts[5]):
        libs.add(parts[5])
cpu = next((l.split(":", 1)[1].strip() for l in open("/proc/cpuinfo") if l.startswith("model name")), "?")
import ctypes, glob
core = {}
for pat, fn in (("numpy.libs/*openblas*.so*", "scipy_openblas_get_corename64_"), ("scipy.libs/*openblas*.so*", "scipy_openblas_get_corename")):
    base = os.path.dirname(np.__file__) if pat.startswith("numpy") else os.path.dirname(scipy.__file__)
    for p in glob.glob(os.path.join(base, "..", pat)):
        try:
            f = getattr(ctypes.CDLL(p), fn); f.restype = ctypes.c_char_p; core[os.path.basename(p)] = f().decode()
        except Exception as e:
            core[os.path.basename(p)] = f"? {e}"
from numpy._core._multiarray_umath import __cpu_dispatch__, __cpu_features__
rec = {
    "openblas_core": core, "numpy_dispatch_targets": [t for t in __cpu_dispatch__ if __cpu_features__.get(t)],
    "cpu_model": cpu, "hostname": platform.node(), "machine_type": meta("machine-type"), "instance": meta("name"),
    "python": sys.version, "python_executable": os.path.realpath(sys.executable), "python_sha256": sha(os.path.realpath(sys.executable)),
    "numpy": np.__version__, "scipy": scipy.__version__, "pymatching": pymatching.__version__,
    "env": {k: os.environ.get(k) for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS", "OPENBLAS_CORETYPE", "MKL_CBWR")},
    "libs_sha256": {p: sha(p) for p in sorted(libs) if os.path.exists(p)},
}
json.dump(rec, open(sys.argv[1], "w"), indent=1, sort_keys=True)
print(cpu, rec["machine_type"], rec["python"].split()[0], len(rec["libs_sha256"]), "libraries")
