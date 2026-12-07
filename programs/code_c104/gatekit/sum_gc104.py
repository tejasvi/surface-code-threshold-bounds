"""REDACTED_NAME: operator summary of one gate session box of the q = .104 certificate (drive_gc104.sh ROLE RUN; the pilot's and
Stage 2's gatekit/sum_g104.py, code_s2, with the certificate's names and role C), from RUN/g<X>/out for each role X in
ROLE (gate records only, seeds GATE_S0 + 1000 x type index and the V-suite's own seeds; never certificate records).  The
verdict lines themselves are made on REDACTED_NAME by kit/verdict_c104.py from the same raw outputs.
Roles A, B, per type: cd3 (K = 3) records against cd1 (single thread), every field but t_pw and maxrss_mb; the peak RSS of
cd3 and cd1 (/usr/bin/time %M) and ceil(1.25 x peak) GiB.  V1-final per tree (tree; on role A also btree): the 7 process
outputs sorted by (type, int(s)) -> sha256 and line count.  Role A: V6 lines with 0 mismatches out of 21.  Role C: the
V3 and V4 result lines (mismatch counts summed), the driver gate's DRV_GATE.txt and the stall gate's STALL_GATE.txt
last lines.  Last line: SUMMARY with the checks that failed (or none).
usage: sum_gc104.py RUN ROLE"""
import sys, os, re, json, math, hashlib

RUN, ROLE = sys.argv[1], sys.argv[2]
TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
fail = []


def recs(O, name):
    p = os.path.join(O, name + ".jsonl")
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.exists(p) else None


def strip(r):
    return {k: v for k, v in r.items() if k not in ("t_pw", "maxrss_mb")}


def peak_gib(O, name):
    p = os.path.join(O, name + ".time")
    rows = [l.split() for l in open(p)] if os.path.exists(p) else []
    rows = [r for r in rows if len(r) == 4 and all(x.replace(".", "", 1).isdigit() for x in r)]
    return int(rows[-1][3]) / 1048576 if rows else None


def v1(O, prefix):
    lines = []
    for j in range(7):
        p = os.path.join(O, f"{prefix}-{j}.v1")
        lines += [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.exists(p) else []
    lines.sort(key=lambda l: (l.split()[0], int(l.split()[1])))
    return hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest(), len(lines)


def result(O, name, head):
    p = os.path.join(O, name + ".out")
    ls = [l.rstrip("\n") for l in open(p) if l.startswith(head)] if os.path.exists(p) else []
    return ls[-1] if ls else None


def last(p):
    ls = [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.exists(p) else []
    return ls[-1] if ls else None


for X in ROLE:
    O = os.path.join(RUN, "g" + X, "out")
    print(f"== role {X} ({O})")
    if X in "AB":
        for t in TYPES:
            a, b = recs(O, f"cd1-{t}"), recs(O, f"cd3-{t}")
            eq = bool(a and b and len(a) == len(b) == 3 and all(strip(x) == strip(y) for x, y in zip(a, b)))
            if not eq:
                fail.append(f"{X} {t} K=3 vs single")
            p3, p1 = peak_gib(O, f"cd3-{t}"), peak_gib(O, f"cd1-{t}")
            print(f"type {t}: K=3 records {'EQUAL' if eq else 'DIFFER'} to single thread; peak K=3 "
                  + (f"{p3:.2f} GiB -> {math.ceil(1.25 * p3)} GiB" if p3 else "MISSING")
                  + "; peak single " + (f"{p1:.2f} GiB" if p1 else "MISSING"))
        trees = ["tree"] + (["btree"] if X == "A" else [])
        got = {w: v1(O, f"v1-{w}") for w in trees}
        for w, (h, k) in got.items():
            print(f"V1-final {w}: sha256 {h[:16]} lines {k}")
            if k != 21:
                fail.append(f"{X} V1-final {w} lines {k}")
        if len({h for h, _ in got.values()}) != 1:
            fail.append(f"{X} V1-final trees differ")
    if X == "A":
        n = 0
        for t in TYPES:
            for k in range(3):
                ln = result(O, f"v6-{t}-{k}", "V6 q=")
                n += bool(ln and "output mismatches 0, weight mismatches 0, flag/nres mismatches 0" in ln)
        print(f"V6: {n}/21 with 0 mismatches")
        if n != 21:
            fail.append(f"V6 {n}/21")
    if X == "C":
        rx3 = re.compile(r"event mismatches (\d+), window-output mismatches (\d+) \(of (\d+)\), bad (\d+)")
        for pre in ("v3a", "v3b"):
            names = sorted((f[:-4] for f in os.listdir(O) if f.startswith(pre + "-") and f.endswith(".out")) if os.path.isdir(O) else [])
            ev = wo = of = bad = n = 0
            for nm in names:
                m = rx3.search(result(O, nm, "V3 S3'") or "")
                if m:
                    n += 1
                    ev, wo, of, bad = ev + int(m.group(1)), wo + int(m.group(2)), of + int(m.group(3)), bad + int(m.group(4))
            print(f"V3 {pre}: {n}/{len(names)} runs with a result line; event mismatches {ev}, window-output mismatches {wo} "
                  f"(of {of}), bad {bad}")
            if n != len(names) or not names or ev or wo:
                fail.append(f"V3 {pre}")
        for nm in ("v4-c0", "v4-c1"):
            ln = result(O, nm, "V4 S3'")
            print(f"V4 {nm}: {ln or 'NO RESULT LINE'}")
            m = re.search(r"block-event mismatches (\d+) of (\d+).*invalid full corrections (\d+) of (\d+)", ln or "")
            if not m or m.group(1) != "0" or m.group(3) != "0":
                fail.append(f"V4 {nm}")
        d = last(os.path.join(RUN, "drvgate", "DRV_GATE.txt"))
        s = last(os.path.join(RUN, "stallgate", "STALL_GATE.txt"))
        print(f"driver gate: {d or 'NO DRV_GATE.txt'}")
        print(f"stall gate: {s or 'NO STALL_GATE.txt'}")
        if not (d and d.endswith(": PASS")):
            fail.append("driver gate")
        if not (s and s.endswith("code_r2 allowed: yes")):
            fail.append("stall gate")
print("SUMMARY", "checks ok" if not fail else "FAILED: " + "; ".join(fail))
