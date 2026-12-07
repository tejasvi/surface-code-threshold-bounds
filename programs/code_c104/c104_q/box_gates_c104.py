"""Box-scope launch gates of the q = .104 certificate (REDACTED_NAME's REG_q104 Sec. 8, list reg/launch_gates_q104.json; the
Stage 2 s2_q/box_gates_s2.py (code_s2) with the certificate's names, the checks the pilot's and Stage 2's):
writes the one-line verdict files PKG/gates_box/<BOX>/C-PINS.txt, C-PLAT.txt and C-CAN.txt on the box, before its
first chunk (c104_q/c104_launch.sh, every launch; a relaunch rewrites them).  The launcher then runs check_gates_v2.py
--phase all --box BOX, which alone decides; this script only measures and writes.
- C-PINS: the pinned records of the mpk2 tree in PKG/pins/ (the tree manifest, its FREEZE record, the BUILD record of
  libndkw_skew3r.so and the BUILD.SHA256SUMS that lists it) have the FINAL's sha256 ("pins"); every file of the tree
  manifest, and the library and its source listed in BUILD.SHA256SUMS, has its listed sha256 under the box base dir.
  PASS line: "PASS C-PINS box=<BOX> tree=<sha8 manifest> freeze=<sha8 FREEZE> build=<sha8 BUILD record>".
- C-PLAT: the box's platform records RESDIR/platform_box<B>.json and platform_r2_box<B>.json (platform_record.py,
  platform_record_r2.py) against the kit's host00 references PKG/platform_mainvm.json and platform_r2_mainvm.json on the
  compared fields of the q = .103 kit's verify_box_c103.py: CPU model, python sha256, numpy / scipy / pymatching
  versions, OpenBLAS core, numpy dispatch targets, the sha256 of every reference library whose name holds one of LIBS
  (by basename; for r2 also libpmp and libndkw_skew3r), and OPENBLAS_CORETYPE = REDACTED_BLAS_KERNEL in the box's environment.  Each
  side's digest = sha256 of its compared fields as sorted JSON (8 hex printed).  PASS line: "PASS C-PLAT box=<BOX>
  platform=<box> kit=<ref> r2=<box r2> kit_r2=<ref r2>" when both pairs are equal; otherwise a FAIL line naming fields.
- C-CAN: RESDIR/v1r_box<B>.txt (v1_replay_r.py with the FINAL's canary_args) and RESDIR/v1r2_box<B>.txt (the same through
  vrun_r2.py T) have the FINAL's canary_sha256.  PASS line: "PASS C-CAN box=<BOX> canary=v1_replay_r q=0.102 L=8 R=15
  n=60 seed=777 v1r=<sha8> v1r2=<sha8>" (parameters from canary_args).
Exit 0 iff all three are PASS lines; 3 otherwise (the files are written either way).
usage: box_gates_c104.py FINAL_JSON PKG_DIR BOX B RESDIR"""
import sys, os, re, json, time, hashlib

final_p, pkg, box, B, resdir = sys.argv[1:6]
assert re.fullmatch(r"[A-Za-z0-9-]+", box), ("box name", box)
d = json.load(open(final_p))
base = os.path.dirname(os.path.abspath(pkg))      # the box base dir holds the tree's files at its top level
LIBS = ("openblas", "_umath_linalg", "_multiarray_umath", "_cpp_pymatching", "_flapack", "_fblas", "_superlu")
FIELDS = ("cpu_model", "python_sha256", "numpy", "scipy", "pymatching", "openblas_core", "numpy_dispatch_targets")


def sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def write(name, line):
    os.makedirs(os.path.join(pkg, "gates_box", box), exist_ok=True)
    p = os.path.join(pkg, "gates_box", box, name + ".txt")
    with open(p + ".tmp", "w") as f:
        f.write(line + "\n")
    os.replace(p + ".tmp", p)
    print(line)
    return line.startswith("PASS ")


def pins():
    pn, why = d["pins"], []
    got = {}
    for k in ("tree_manifest", "freeze", "build", "build_sums"):
        p = os.path.join(pkg, pn[k]["file"])
        got[k] = sha(p) if os.path.isfile(p) else "missing"
        if got[k] != pn[k]["sha256"]:
            why.append(f"{k} record {got[k][:8]}")
    if not why:
        rows = [l.split() for l in open(os.path.join(pkg, pn["tree_manifest"]["file"])) if l.strip()]
        bad = [p for h, p in rows if not os.path.isfile(os.path.join(base, p)) or sha(os.path.join(base, p)) != h]
        if bad or len(rows) != int(pn["tree_files"]):
            why.append(f"tree files {len(rows)} listed, {len(bad)} differ (e.g. {bad[:2]})")
        prefix = pn["tree_dir_name"] + "/"
        for h, p in (l.split() for l in open(os.path.join(pkg, pn["build_sums"]["file"])) if l.strip()):
            q = os.path.join(base, p[len(prefix):]) if p.startswith(prefix) else os.path.join(pkg, "pins", p)
            if not os.path.isfile(q) or sha(q) != h:
                why.append(f"BUILD entry {p}")
    if why:
        return write("C-PINS", f"FAIL C-PINS box={box} " + "; ".join(why))
    return write("C-PINS", f"PASS C-PINS box={box} tree={got['tree_manifest'][:8]} freeze={got['freeze'][:8]} "
                            f"build={got['build'][:8]}")


def sel(rec, ref, libs, env_value):
    hb = {os.path.basename(p): v for p, v in rec.get("libs_sha256", {}).items()}
    lib = {os.path.basename(p): hb.get(os.path.basename(p)) for p in ref["libs_sha256"] if any(s in p for s in libs)}
    return dict({k: rec.get(k) for k in FIELDS}, libs=lib, OPENBLAS_CORETYPE=env_value)


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True).encode()).hexdigest()[:8]


def plat():
    out, why = [], []
    for boxf, reff, libs in ((f"platform_box{B}.json", "platform_mainvm.json", LIBS),
                             (f"platform_r2_box{B}.json", "platform_r2_mainvm.json", LIBS + ("libpmp", "libndkw_skew3r"))):
        rec, ref = json.load(open(os.path.join(resdir, boxf))), json.load(open(os.path.join(pkg, reff)))
        a = sel(rec, ref, libs, rec.get("env", {}).get("OPENBLAS_CORETYPE"))
        b = sel(ref, ref, libs, "REDACTED_BLAS_KERNEL")
        why += [f"{reff}:{k}" for k in sorted(b) if a.get(k) != b.get(k)]
        out += [digest(a), digest(b)]
    line = f"C-PLAT box={box} platform={out[0]} kit={out[1]} r2={out[2]} kit_r2={out[3]}"
    return write("C-PLAT", ("PASS " + line) if not why else ("FAIL " + line + " differ: " + " ".join(why)[:300]))


def can():
    a = d["canary_args"]
    assert a == ["0.102", "8", "15", "15", "16", "60", "777"], a
    h = []
    for name, f in (("v1_replay_r.py", f"v1r_box{B}.txt"), ("v1_replay_r.py@code_r2", f"v1r2_box{B}.txt")):
        p = os.path.join(resdir, f)
        h.append((sha(p) if os.path.isfile(p) else "missing", d["canary_sha256"][name]))
    line = f"C-CAN box={box} canary=v1_replay_r q={a[0]} L={a[1]} R={a[2]} n={a[5]} seed={a[6]} v1r={h[0][0][:8]} v1r2={h[1][0][:8]}"
    return write("C-CAN", ("PASS " + line) if all(x == y for x, y in h) else ("FAIL " + line + " (references differ)"))


gd = os.path.join(pkg, "gates_box", box)
stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
for name in ("C-PINS", "C-PLAT", "C-CAN"):       # an earlier launch's verdicts never stand for this one: kept aside
    p = os.path.join(gd, name + ".txt")
    if os.path.exists(p):
        os.makedirs(os.path.join(gd, "prev"), exist_ok=True)
        os.replace(p, os.path.join(gd, "prev", f"{name}.{stamp}.{os.getpid()}.txt"))
ok = []
for name, fn in (("C-PINS", pins), ("C-PLAT", plat), ("C-CAN", can)):
    try:
        ok.append(fn())
    except Exception as e:                         # a missing or unreadable record is a FAIL line, never a stale PASS
        ok.append(write(name, f"FAIL {name} box={box} error: {type(e).__name__}: {str(e)[:120]}"))
sys.exit(0 if all(ok) else 3)
