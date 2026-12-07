"""developer 2: platform record for the D1 certificate (template v1, Section 3).
usage: python platform_record.py OUT.json
Imports the decoder stack (numpy, scipy, pymatching, phwin, certjoint), then records: host, CPU model string, Python
version and executable sha256, the sha256 of every shared object mapped into this process (/proc/self/maps), the
versions of numpy/scipy/pymatching, and the thread environment variables."""
import sys, os, json, hashlib, platform, socket
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy, scipy, pymatching
import scipy.sparse, scipy.sparse.csgraph
import phwin, certjoint                                   # noqa: F401  (load everything the driver loads)


def sha(fn):
    h = hashlib.sha256()
    with open(fn, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


libs = set()
for line in open("/proc/self/maps"):
    parts = line.split()
    if len(parts) >= 6 and (".so" in parts[5]) and os.path.isfile(parts[5]):
        libs.add(parts[5])
cpu = ""
for line in open("/proc/cpuinfo"):
    if line.startswith("model name"):
        cpu = line.split(":", 1)[1].strip()
        break
rec = dict(host=socket.gethostname(), cpu_model=cpu, python=sys.version, python_exe=sys.executable,
           python_exe_sha256=sha(os.path.realpath(sys.executable)), numpy=numpy.__version__, scipy=scipy.__version__,
           pymatching=pymatching.__version__, platform=platform.platform(),
           env={k: os.environ.get(k) for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                                               "RAYON_NUM_THREADS", "OPENBLAS_CORETYPE")},
           libs_sha256={fn: sha(fn) for fn in sorted(libs)},
           code_sha256={fn: sha(os.path.join(os.path.dirname(os.path.abspath(__file__)), fn))
                        for fn in ("phwin.py", "certjoint.py", "certify.py", "an_cert.py")})
json.dump(rec, open(sys.argv[1], "w"), indent=1, sort_keys=True)
print(json.dumps(dict(host=rec["host"], cpu=cpu, nlibs=len(libs), python=sys.version.split()[0])))
