"""Launch-gate check of a frozen q = .104 registration, v2 (REDACTED_NAME; check_gates.py REDACTED_SHA with REDACTED_NAME B4.93 f1-f5,
n1 and (i)).  The FINAL JSON carries the frozen gate list, copied by the kit generator from the rule / REG author's
machine-readable list (a file in the frozen package, listed in the rule's manifest):
  "launch_gates": [{"name": NAME, "aliases": [..], "file": PATH under the package dir ("{box}" in it for box scope),
                    "phase": "pre" | "post", "scope": "run" | "box", "line": "first" | "last",
                    "pass": "^...$" (required, anchored, naming the gate's q / L / R / Rm / mband / engine / n as needed),
                    "source": "RULE Sec. E l.NNN: <the text, which contains the name or an alias>"}, ...],
  "launch_gates_source": {"file": PATH of the list file in the package, "sha256": SHA},
  "sha256": {..., "<path of each pre-freeze run-scope gate file>": SHA, ...}.
- phase "pre": run before the freeze; the PASS file is in the frozen package and its sha256 is a FINAL entry.
- phase "post": run after the freeze; the PASS file is in gates_launch/, listed in gates_launch/SHA256SUMS, whose OTS
  stamp gates_launch/SHA256SUMS.ots must carry the OpenTimestamps header and the digest sha256(SHA256SUMS).
- scope "box": a per-box gate (canary, platform record); its path holds "{box}", filled by --box NAME on the box; on
  MAIN (generator, sync) it is reported as deferred, never as passed.
- line "first": the first line that is not blank and does not start with "#"; "last": the last non-blank line.  That
  line must match "pass" (re.fullmatch).
- --phase pre (the generator's FINAL step): post gates are reported as deferred; --phase all (the box sync, the launcher):
  every run-scope gate is required, and box-scope gates too when --box is given.
Checks, each failure named: the list (non-empty, unique names, required keys and values, anchored pass, box paths hold
"{box}" and run paths do not, each source contains the name or an alias, equality with the list file, whose sha256 is
launch_gates_source.sha256), then every required gate.  Prints one line per gate, "GATE <name>: OK <file> <sha8>",
"GATE <name>: DEFERRED (<why>)" or "GATE <name>: <reason>", then "GATES OK n/m required" or "GATES FAIL k/m required".
Exit 0 iff every required gate is OK and the list is valid; 8 otherwise.
usage: check_gates_v2.py FINAL_JSON PKG_DIR [--phase pre|all] [--box NAME]"""
import sys, os, re, json, hashlib

OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
KEYS = ("name", "file", "phase", "scope", "line", "pass", "source")


def sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def ots_digest(p):
    """The file digest an OpenTimestamps proof commits to (major version 1, file hash op sha256 = 0x08), or None."""
    b = open(p, "rb").read()
    if not b.startswith(OTS_MAGIC) or len(b) < len(OTS_MAGIC) + 34:
        return None
    i = len(OTS_MAGIC)
    if b[i] != 1 or b[i + 1] != 0x08:
        return None
    return b[i + 2:i + 34].hex()


def verdict_line(p, which):
    lines = [l.rstrip("\n") for l in open(p, errors="replace")]
    lines = [l for l in lines if l.strip()]
    if which == "first":
        lines = [l for l in lines if not l.lstrip().startswith("#")]
        return lines[0] if lines else ""
    return lines[-1] if lines else ""


def list_errors(gates):
    err = []
    names = [g.get("name") for g in gates]
    if len(set(names)) != len(names) or not all(names):
        err.append("names missing or repeated")
    for g in gates:
        n = g.get("name")
        miss = [k for k in KEYS if not g.get(k)]
        if miss:
            err.append(f"{n}: missing {', '.join(miss)}")
            continue
        if g["phase"] not in ("pre", "post"):
            err.append(f"{n}: unknown phase {g['phase']!r}")
        if g["scope"] not in ("run", "box"):
            err.append(f"{n}: unknown scope {g['scope']!r}")
        if g["line"] not in ("first", "last"):
            err.append(f"{n}: unknown line {g['line']!r}")
        if not (g["pass"].startswith("^") and g["pass"].endswith("$")):
            err.append(f"{n}: pass regex {g['pass']!r} is not anchored ^...$")
        if (g["scope"] == "box") != ("{box}" in g["file"]):
            err.append(f"{n}: scope {g['scope']} with file {g['file']}")
        if g["scope"] == "box" and g["phase"] == "post":
            err.append(f"{n}: a box gate cannot be a post-freeze package gate")
        al = [n] + list(g.get("aliases") or [])
        if not any(a.lower() in g["source"].lower() for a in al):
            err.append(f"{n}: source {g['source'][:60]!r} names neither {n} nor an alias")
    return err


def main():
    a = sys.argv[1:]
    final_p, pkg = a[0], a[1]
    phase = a[a.index("--phase") + 1] if "--phase" in a else "all"
    box = a[a.index("--box") + 1] if "--box" in a else None
    if phase not in ("pre", "all"):
        print(f"unknown --phase {phase}")
        return 8
    d = json.load(open(final_p))
    gates = d.get("launch_gates")
    if not isinstance(gates, list) or not gates:
        print("GATE LIST: missing or empty in the FINAL")
        print("GATES FAIL 0/0 required")
        return 8
    lerr = ["GATE LIST: " + e for e in list_errors(gates)]
    src = d.get("launch_gates_source") or {}
    sp = os.path.join(pkg, src.get("file", ""))
    if not src.get("file") or not os.path.isfile(sp):
        lerr.append(f"GATE LIST: source file {src.get('file')} not in the package")
    elif sha(sp) != src.get("sha256"):
        lerr.append(f"GATE LIST: source file {src['file']} does not match launch_gates_source.sha256")
    elif json.load(open(sp)) != gates:
        lerr.append(f"GATE LIST: the FINAL's launch_gates differ from {src['file']}")
    post, ots_ok = {}, False
    gl = os.path.join(pkg, "gates_launch", "SHA256SUMS")
    if os.path.isfile(gl):
        for line in open(gl):
            if line.strip():
                h, p = line.rstrip("\n").split(None, 1)
                post[os.path.join("gates_launch", p.lstrip("*"))] = h
        ots_ok = os.path.isfile(gl + ".ots") and ots_digest(gl + ".ots") == sha(gl)
    req = ok = 0
    for g in gates:
        name = g.get("name")
        if any(not g.get(k) for k in KEYS):
            continue
        if g["phase"] == "post" and phase == "pre":
            print(f"GATE {name}: DEFERRED (post-freeze gate; --phase pre)")
            continue
        if g["scope"] == "box" and box is None:
            print(f"GATE {name}: DEFERRED (box gate; checked on each box with --box)")
            continue
        req += 1
        rel = g["file"].replace("{box}", box) if g["scope"] == "box" else g["file"]
        p = os.path.join(pkg, rel)
        if not os.path.isfile(p):
            print(f"GATE {name}: MISSING {rel}")
            continue
        h = sha(p)
        if g["phase"] == "pre" and g["scope"] == "run" and d.get("sha256", {}).get(rel) != h:
            print(f"GATE {name}: {rel} sha256 {h[:8]} is not the FINAL's entry")
            continue
        if g["phase"] == "post":
            if post.get(rel) != h:
                print(f"GATE {name}: {rel} sha256 {h[:8]} is not in gates_launch/SHA256SUMS")
                continue
            if not ots_ok:
                print(f"GATE {name}: gates_launch/SHA256SUMS.ots missing, not an OTS proof, or not of sha256(SHA256SUMS)")
                continue
        v = verdict_line(p, g["line"])
        if not re.fullmatch(g["pass"], v):
            print(f"GATE {name}: {rel} {g['line']} line {v[:70]!r} does not match {g['pass']!r}")
            continue
        print(f"GATE {name}: OK {rel} {h[:8]}")
        ok += 1
    for e in lerr:
        print(e)
    if ok == req and not lerr:
        print(f"GATES OK {ok}/{req} required (phase {phase}{', box ' + box if box else ''})")
        return 0
    print(f"GATES FAIL {req - ok}/{req} required" + (f" and {len(lerr)} list error(s)" if lerr else ""))
    return 8


if __name__ == "__main__":
    sys.exit(main())
