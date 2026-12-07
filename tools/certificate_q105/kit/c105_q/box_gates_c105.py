"""Box-scope launch gates of a q = .105 kit registration (REDACTED_NAME; the margin study's m103_q/box_gates_m103.py with the gate
prefix, the platform references and the canary arguments taken from the FINAL): writes the one-line verdict files
PKG/gates_box/<BOX>/<P>-PINS.txt, <P>-PLAT.txt and <P>-CAN.txt on the box, before its first chunk (c105_q/c105_launch.sh,
every launch; a relaunch rewrites them, the earlier verdicts kept aside in prev/). P = the FINAL's "gate_prefix" (C2 for
the characterization, C for the certificate). The launcher then runs check_gates_v2.py --phase all --box BOX, which
alone decides; this script only measures and writes.
- <P>-PINS: the engine tree's manifest and its pinned records in PKG/pins/ (FINAL "pins": the manifest and named records
  such as a kernel BUILD record) have the FINAL's sha256; every file of the tree manifest has its listed sha256 under
  the box base dir.
- <P>-PLAT: the box's platform records RESDIR/platform_box<B>.json and platform_r2_box<B>.json against the kit's
  references PKG/<platform_refs.base> and PKG/<platform_refs.r2> (on M4: the M4 records of MG-2) on the compared fields:
  CPU model, python sha256, numpy / scipy / pymatching versions, OpenBLAS core, numpy dispatch targets, the sha256 of
  every reference library whose name holds one of LIBS (for r2 also libpmp and libndkw_skew3r), and OPENBLAS_CORETYPE =
  REDACTED_BLAS_KERNEL in the box's environment. PASS when both pairs are equal; otherwise a FAIL line naming fields.
- <P>-CAN: RESDIR/v1r_box<B>.txt (v1_replay_r.py with the FINAL's canary_args) and RESDIR/v1r2_box<B>.txt (the same through
  vrun_r2.py T) have the FINAL's canary_sha256.
Exit 0 iff all three are PASS lines; 3 otherwise (the files are written either way).
usage: box_gates_c105.py FINAL_JSON PKG_DIR BOX B RESDIR"""
import sys, os, re, json, time, hashlib

final_p, pkg, box, B, resdir = sys.argv[1:6]
assert re.fullmatch(r"[A-Za-z0-9-]+", box), ("box name", box)
d = json.load(open(final_p))
P = d["gate_prefix"]
assert re.fullmatch(r"[A-Z][A-Z0-9]{0,3}", P), ("gate prefix", P)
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
    """the engine tree's manifest and pinned records (FINAL "pins": {"tree_manifest": {file, sha256}, "records": {name:
    {file, sha256}}, "tree_files": N}) at their sha256 in PKG; every manifest file at its sha256 under the box base"""
    pn, why = d["pins"], []
    got = {}
    recs = dict(pn.get("records", {}), tree_manifest=pn["tree_manifest"])
    for k, r in sorted(recs.items()):
        p = os.path.join(pkg, r["file"])
        got[k] = sha(p) if os.path.isfile(p) else "missing"
        if got[k] != r["sha256"]:
            why.append(f"{k} record {got[k][:8]}")
    if not why:
        rows = [l.split() for l in open(os.path.join(pkg, pn["tree_manifest"]["file"])) if l.strip()]
        rows = [(h, p[2:] if p.startswith("./") else p) for h, p in rows]
        bad = [p for h, p in rows if not os.path.isfile(os.path.join(base, p)) or sha(os.path.join(base, p)) != h]
        if bad or len(rows) != int(pn["tree_files"]):
            why.append(f"tree files {len(rows)} listed, {len(bad)} differ (e.g. {bad[:2]})")
    if why:
        return write(f"{P}-PINS", f"FAIL {P}-PINS box={box} " + "; ".join(why))
    return write(f"{P}-PINS", f"PASS {P}-PINS box={box} " + " ".join(f"{k}={got[k][:8]}" for k in sorted(got)))


def sel(rec, ref, libs, env_value):
    hb = {os.path.basename(p): v for p, v in rec.get("libs_sha256", {}).items()}
    lib = {os.path.basename(p): hb.get(os.path.basename(p)) for p in ref["libs_sha256"] if any(s in p for s in libs)}
    return dict({k: rec.get(k) for k in FIELDS}, libs=lib, OPENBLAS_CORETYPE=env_value)


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True).encode()).hexdigest()[:8]


def plat():
    out, why = [], []
    refs = d["platform_refs"]
    for boxf, reff, libs in ((f"platform_box{B}.json", refs["base"], LIBS),
                             (f"platform_r2_box{B}.json", refs["r2"], LIBS + ("libpmp", "libndkw_skew3r"))):
        rec, ref = json.load(open(os.path.join(resdir, boxf))), json.load(open(os.path.join(pkg, reff)))
        a = sel(rec, ref, libs, rec.get("env", {}).get("OPENBLAS_CORETYPE"))
        b = sel(ref, ref, libs, "REDACTED_BLAS_KERNEL")
        why += [f"{reff}:{k}" for k in sorted(b) if a.get(k) != b.get(k)]
        out += [digest(a), digest(b)]
    line = f"{P}-PLAT box={box} platform={out[0]} kit={out[1]} r2={out[2]} kit_r2={out[3]}"
    return write(f"{P}-PLAT", ("PASS " + line) if not why else ("FAIL " + line + " differ: " + " ".join(why)[:300]))


def can():
    a = d["canary_args"]
    assert isinstance(a, list) and len(a) == 7, a
    h = []
    for name, f in (("v1_replay_r.py", f"v1r_box{B}.txt"), ("v1_replay_r.py@code_r2", f"v1r2_box{B}.txt")):
        p = os.path.join(resdir, f)
        h.append((sha(p) if os.path.isfile(p) else "missing", d["canary_sha256"][name]))
    line = (f"{P}-CAN box={box} canary=v1_replay_r q={a[0]} L={a[1]} R={a[2]} n={a[5]} seed={a[6]} v1r={h[0][0][:8]} "
            f"v1r2={h[1][0][:8]}")
    return write(f"{P}-CAN", ("PASS " + line) if all(x == y for x, y in h) else ("FAIL " + line + " (references differ)"))


gd = os.path.join(pkg, "gates_box", box)
stamp = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime())
names = (f"{P}-PINS", f"{P}-PLAT", f"{P}-CAN")
for name in names:                                 # an earlier launch's verdicts never stand for this one: kept aside
    p = os.path.join(gd, name + ".txt")
    if os.path.exists(p):
        os.makedirs(os.path.join(gd, "prev"), exist_ok=True)
        os.replace(p, os.path.join(gd, "prev", f"{name}.{stamp}.{os.getpid()}.txt"))
ok = []
for name, fn in zip(names, (pins, plat, can)):
    try:
        ok.append(fn())
    except Exception as e:                         # a missing or unreadable record is a FAIL line, never a stale PASS
        ok.append(write(name, f"FAIL {name} box={box} error: {type(e).__name__}: {str(e)[:120]}"))
sys.exit(0 if all(ok) else 3)
