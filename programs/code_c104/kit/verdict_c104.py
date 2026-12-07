"""Verdict lines of the q = .104 certificate's launch gates (REDACTED_NAME's REG_q104 Sec. 8; its list launch_gates_q104.json,
generated from the filled REG's table), made on REDACTED_NAME from the raw outputs, never from a summary.  The Stage 2
kit/verdict_s2.py (code_s2) with the certificate's names: every line starts with the gate's full name (C-G6@<L> etc.,
so the host00 C-V6 and the box C-V6@<L> stay apart), and the verdict file is <GATE>.txt.
Writes OUT/<GATE>.txt (one line: "PASS ..." in the agreed form, or "FAIL ..." naming what failed) and
OUT/<GATE>.evidence.txt (every input file with its sha256, and the numbers behind the line); both must not exist.  Exit 0
for a PASS line, 3 for a FAIL line.  Gate-run outputs are those of gatekit/drive_gc104.sh (RUN_X/g<X>/out, X = A, B):
cd3-<type> and cd1-<type> (seeds S0 + 1000 x type index), v1-tree-<J> / v1-btree-<J>, v6-<type>-<k>.
  C-FREEZE REG_MAN REG_OTS KIT_MAN KIT_OTS   each .ots is an OpenTimestamps version-1 sha256 proof of exactly its manifest
        (the REG manifest, the kit manifest); line "C-FREEZE reg=<sha256> reg_ots=<digest> kit=<sha256> kit_ots=<digest>".
  C-SEED AUDIT Q BASE BULK_CHUNKS EDGE_CHUNKS [STEP_TYPE]   the seed audit (its JSON): the spans are exactly the seven
        types' BASE + STEP_TYPE x i_t + chunk, chunks 0 .. BULK_CHUNKS - 1 (bulk) and 0 .. EDGE_CHUNKS - 1 (each edge
        type), STEP_TYPE 1,000,000 (REG Sec. 4; a TEST passes its own); no clash is listed and no known range meets a span
        (re-checked here); line "C-SEED q=<Q> base=<BASE> types=7 bulk_chunks=<n> edge_chunks=<n> overlaps=<n>".
  C-G6@L Q L S0 RUN_A RUN_B     the K = 3 driver jobs cd3-<type> at (L, 1.5L - 1) on each box: 3 lean records each in the
        design; MemoryMax per type = ceil(1.25 x the largest cd3 peak RSS over both boxes, /usr/bin/time %M in GiB); line
        "C-G6@<L> q=<Q> L= R= Rm= mband= eng=code_r2 K=3 types=7 samples=<n> memorymax=<7 integers in type order>".
  C-V1K3@L Q L S0 RUN_A RUN_B   the 21 lean records of cd3 (K = 3) and of cd1 (single thread, the same seeds) on each box:
        hash = sha256 of the records without t_pw and maxrss_mb as sorted-key JSON, ordered by (type, s), a newline after
        each (16 hex); PASS iff the four hashes are one and every job is in the design.
  C-V1F@L Q L RUN_A RUN_B       V1-final (cert_q/v1_final_q.py, 7 processes, 3 per type, seed 777): the mpk2 tree's lines
        on both boxes and the base tree's on box A, each sorted by (type, int(s)); PASS iff 21 lines each and one hash.
  C-V6@L Q L RUN_A              V6 (vrun_r2.py F v6_gauge_r.py, eng code_r2): the last "V6 q=" line of v6-<type>-<k>.out,
        k = 0, 1, 2, with this (q, L, R, Rm, mband) and type; mismatches = the sum of the output, weight and flag/nres
        mismatches; PASS iff 21 samples and 0 mismatches.
  C-V1 | C-V2 | C-V5r2 | C-V6 VSDIR SNAP_SUMS   the host00 V-suite (kit/vsuite_c104.sh SNAP VSDIR all, REG Sec. 5) on the
        snapshot whose SHA256SUMS is SNAP_SUMS (VSDIR/SNAPSHOT.txt must name it; kit = its sha8): each job's command file
        must be the runner's command on that snapshot and its guard log must end in "command exited 0"; outs = the first 16
        hex of the sha256 of the sorted "sha256  file" list of the gate's output files (listed in the evidence).
        C-V1: V1_L8 / V1_L16 / V1_L24 (v1 battery, seed 777): PASS iff 7/7 types identical and 0 mismatches at each
          geometry; line "C-V1 q=0.104 kit=<sha8> geoms=8:11,16:23,24:35 eng=code_r2 types=7 identical=<n>/21 outs=<16hex>".
        C-V2: V2_L8 / V2_L16 / V2_L24 (10 trials each, seed 2102): PASS iff 30 trials and 0 mismatching; line "C-V2
          q=0.104 kit=<sha8> geoms=8:11,16:23,24:35 eng=code_r2 trials=<n> seed=2102 mismatching=<n> outs=<16hex>".
        C-V5r2: V5r2 (kit/test_v5r2_c104.py): PASS iff 6 windows, the q = .104 window among them, and worst <= 1e-10; line
          "C-V5r2 q=0.104 kit=<sha8> eng=code_r2 windows=<n> worst=<the printed value> tol=1e-10 outs=<16hex>".
        C-V6: V6_L8 (all types) and V6_L16_<type> / V6_L24_<type> (100 per type, seed 6102): PASS iff 6,300 decodes and 0
          output, weight and flag/nres mismatches; line "C-V6 q=0.104 kit=<sha8> geoms=8:11,16:23,24:35 eng=code_r2 types=7
          decodes=<n> seed=6102 mismatches=<n> outs=<16hex>".
  Role C of the gate session (gatekit/drive_gc104.sh C or BC; RUN_C = its pulled run dir):
  C-V3 Q V3L V3N RUN_C          V3 (ccwin_pw_r.py through vrun_r2.py T): the "V3 S3'" line of gC/out/v3a-<k>.out (Rm = R,
        seeds 3110 + k) and v3b-<k>.out (Rm = L - 1, seeds 3130 + k), k < V3N, at (V3L, 1.5 V3L - 1), n = 1, q = Q;
        PASS iff all 2 x V3N lines are there and every event and window-output mismatch count is 0; line "C-V3 q=<Q>
        L=<L> R=<R> mband=<R+1> eng=code_r2 runs=<n> rm=<R>,<L-1> seeds=3110-<..>,3130-<..> event_mismatches=<n>
        window_mismatches=<n> windows=<n>".
  C-V4 Q V3L V4N RUN_C          V4 (fullcode_pw_r.py, 8 x 8 blocks, n = V4N): the "V4 S3'" lines of gC/out/v4-c0.out (seed
        4102) and v4-c1.out (seed 4104); PASS iff both are there with 0 block-event mismatches and 0 invalid full
        corrections; line "C-V4 q=<Q> L=<L> R=<R> Rm=<R> mband=<R+1> eng=code_r2 blocks=8x8 samples=<n> seeds=4102,4104
        block_event_mismatches=<n> block_events=<n> invalid=<n>".
  C-G1 | C-G2 Q L RUN_C         the driver gate (gatekit/drv_gate_c104.sh): the last line of drvgate/DRV_GATE.txt at
        (Q, L, 1.5L - 1), engine code_r2; both PASS only if it ends in ": PASS" (one run checks both), C-G1 with
        "equivalence 21/21", C-G2 with "resume 2/2"; lines "C-G1 q=<Q> L= R= Rm= mband= eng=code_r2 equivalence=<a>/<b>"
        and "C-G2 q=<Q> L= R= Rm= mband= eng=code_r2 resume=<c>/2".
  C-G3 SL SC SN RUN_C           the stall gate (the tree's cert_q/stall_gate_q.sh SL 1.5SL-1 9412404 SC SN, which samples
        at q = 0.102 by design): the last line of stallgate/STALL_GATE.txt; PASS iff it is of this (L, R, seed, cap, n) and
        ends in "code_r2 allowed: yes"; line "C-G3 q=0.102 L=<L> R=<R> Rm=<R> mband=<R+1> seed=9412404 cap=<SC> n=<SN>
        code_r2_allowed=yes|no".
  C-G8 G8DIR SNAP_SUMS          the g8 re-test on the certificate kit (kit/test_c104_local.sh step g8): kit = sha8 of
        SNAP_SUMS.
  C-KITTEST SUMMARY SNAP_SUMS   the kit TEST's summary (kit/test_c104_local.sh step summary: a "#snapshot sha256=<...>"
        line, then "step<TAB>rc<TAB>ok|FAIL" per step); PASS iff the snapshot is SNAP_SUMS's and every step is ok; line
        "C-KITTEST kit=<sha8> steps=<ok>/<n>".
  C-LOOKTEST SUMMARY LOOK_PROG FINAL   the look program's TEST at the registered sizes and c_j (kit/test_look_c104.py's
        summary: "#look sha256=<...>", "#sizes bulk=<n1>,<n2>,<n3>:<c1>,<c2>,<c3> edge=<...>", then "case<TAB>ok|FAIL" per
        case); PASS iff the look program and the sizes are the FINAL's and every case is ok; line "C-LOOKTEST
        look=<sha8> bulk=<n1>,<n2>,<n3>:<c1>,<c2>,<c3> edge=<...> cases=<ok>/<n>" (n_j in samples).
usage: verdict_c104.py GATE OUT ARG..."""
import sys, os, re, json, math, hashlib

TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
gate, out, a = sys.argv[1], sys.argv[2], sys.argv[3:]
base_name, _, gate_l = gate.partition("@")
ev = []                                            # evidence lines


def sha(p):
    with open(p, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def used(p):
    ev.append(f"input {p} sha256 {sha(p) if os.path.isfile(p) else 'missing'}")
    return p


def finish(ok, line):
    os.makedirs(out, exist_ok=True)
    vp, ep = os.path.join(out, gate + ".txt"), os.path.join(out, gate + ".evidence.txt")
    with open(vp, "x") as f:
        f.write(line + "\n")
    with open(ep, "x") as f:
        f.write(f"# evidence of {gate}.txt (sha256 {sha(vp)}): {line}\n" + "".join(e + "\n" for e in ev))
    print(line)
    sys.exit(0 if ok else 3)


def ots_digest(p):
    o = open(p, "rb").read() if os.path.isfile(p) else b""
    return o[33:65].hex() if o[:31] == OTS_MAGIC and o[31:33] == b"\x01\x08" and len(o) >= 65 else "none"


def params(q, L):
    R = 3 * int(L) // 2 - 1
    return float(q), int(L), R, R, R + 1


def point_gate(L):
    """a gate <NAME>@<L> must be called with that point"""
    if gate_l != str(int(L)):
        print(f"gate {gate} called with L {L}: the gate name must carry the point (<NAME>@{L})")
        sys.exit(2)


def recs(run, role, name):
    p = used(os.path.join(run, "g" + role, "out", name + ".jsonl"))
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.isfile(p) else []


def in_design(rs, P, t, seed):
    q, L, R, Rm, mb = P
    return len(rs) == 3 and all(r.get("q") == q and r.get("L") == L and r.get("R") == R and r.get("Rm") == Rm
                                and r.get("mband") == mb and r.get("eng") == "code_r2" and r.get("type") == t
                                and r.get("seed") == seed and r.get("s") == s and "stalled" not in r
                                for s, r in enumerate(rs))


def peak_gib(run, role, name):
    p = used(os.path.join(run, "g" + role, "out", name + ".time"))
    rows = [l.split() for l in open(p)] if os.path.isfile(p) else []
    rows = [r for r in rows if len(r) == 4 and all(x.replace(".", "", 1).isdigit() for x in r)]
    return int(rows[-1][3]) / 1048576 if rows else None


def rec_hash(rows):
    canon = [json.dumps({k: v for k, v in r.items() if k not in ("t_pw", "maxrss_mb")}, sort_keys=True) for r in rows]
    return hashlib.sha256(("\n".join(canon) + "\n").encode()).hexdigest()[:16], len(canon)


def v1_hash(run, role, prefix):
    lines = []
    for j in range(7):
        p = used(os.path.join(run, "g" + role, "out", f"{prefix}-{j}.v1"))
        lines += [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    lines.sort(key=lambda l: (l.split()[0], int(l.split()[1])))
    return hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()[:16], len(lines)


def ptxt(qs, P):
    return f"q={qs} L={P[1]} R={P[2]} Rm={P[3]} mband={P[4]} eng=code_r2"


def summary(p):
    rows = [l.rstrip("\n").split("\t") for l in open(used(p)) if l.strip()]
    ev.extend("\t".join(r) for r in rows)
    return rows


if gate == "C-FREEZE":
    rm, ro, km, ko = (used(x) for x in a[:4])
    hr, hk, dr, dk = sha(rm), sha(km), ots_digest(ro), ots_digest(ko)
    ev += [f"REG manifest {hr}; its OTS digest {dr}", f"kit manifest {hk}; its OTS digest {dk}"]
    ok = dr == hr and dk == hk
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-FREEZE reg={hr} reg_ots={dr} kit={hk} kit_ots={dk}")
elif gate == "C-SEED":
    audit, qs, base, nb, ne = a[0], a[1], int(a[2]), int(a[3]), int(a[4])
    st = int(a[5]) if len(a) > 5 else 1_000_000
    d = json.load(open(used(audit)))
    want = {t: (base + st * i, base + st * i + (nb if t == "bulk" else ne) - 1) for i, t in enumerate(TYPES)}
    got = {s["span"]: (s["first"], s["last"]) for s in d.get("spans", [])}
    meet = [k["source"] for k in d.get("known_ranges", [])
            if any(not (k["last"] < f or k["first"] > l) for f, l in want.values())]
    span_clash = sum(int(s.get("clash", 0)) for s in d.get("spans", []))
    ov = len(d.get("clashes", [])) + len(meet)
    ev += [f"seed step per type {st}; chunks bulk {nb}, edge {ne}", f"spans in the audit: {sorted(got.items())}",
           f"spans of the design: {sorted(want.items())}",
           f"known ranges {len(d.get('known_ranges', []))}, meeting a span: {meet}", f"clashes {d.get('clashes')}",
           f"per-span clash counts total {span_clash}", f"the audit's own verdict: {d.get('verdict')}"]
    ok = got == want and ov == 0 and span_clash == 0 and max(nb, ne) <= st
    line = f"C-SEED q={qs} base={base} types=7 bulk_chunks={nb} edge_chunks={ne} overlaps={ov}"
    finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if ok or got == want else " (the audit's spans differ)"))
elif base_name in ("C-G6", "C-V1K3"):
    qs, L, S0, runs = a[0], a[1], int(a[2]), [(a[3], "A"), (a[4], "B")]
    point_gate(L)
    P = params(qs, L)
    bad, peaks, hs, n3 = [], {}, {}, {}
    for run, role in runs:
        k3all, k1all = [], []
        for i, t in enumerate(TYPES):
            k3, k1 = recs(run, role, f"cd3-{t}"), recs(run, role, f"cd1-{t}")
            for nm, rs in (("cd3", k3), ("cd1", k1)):
                if not in_design(rs, P, t, S0 + 1000 * i):
                    bad.append(f"{role} {nm}-{t}: {len(rs)} records, not 3 in the design")
            k3all += k3; k1all += k1
            pk = peak_gib(run, role, f"cd3-{t}")
            if pk is None:
                bad.append(f"{role} cd3-{t}: no peak")
            peaks.setdefault(t, []).append(pk or 0.0)
        hs[role] = (rec_hash(k3all), rec_hash(k1all))
        n3[role] = len(k3all)
        ev.append(f"box {role} ({run}): K=3 records hash {hs[role][0][0]} lines {hs[role][0][1]}; single hash "
                  f"{hs[role][1][0]} lines {hs[role][1][1]}")
    if base_name == "C-G6":
        mm = [math.ceil(1.25 * max(peaks[t])) for t in TYPES]
        nw = min(64, 2650 // max(mm)) if max(mm) > 0 else 0
        ev += [f"peak GiB per type (A, B): " + "; ".join(f"{t} {peaks[t][0]:.3f}, {peaks[t][1]:.3f}" for t in TYPES),
               f"MemoryMax = ceil(1.25 x max peak): {dict(zip(TYPES, mm))}; jobs per box min(64, floor(2650 / {max(mm)})) = {nw}"]
        n = min(n3.values())
        ok = not [b for b in bad if "cd3" in b] and n == 21
        line = f"{gate} {ptxt(qs, P)} K=3 types=7 samples={n} memorymax={','.join(map(str, mm))}"
        finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if ok else " (" + "; ".join(bad)[:200] + ")"))
    else:
        h = {hs[r][0][0] for r in hs} | {hs[r][1][0] for r in hs}
        lines = {hs[r][i][1] for r in hs for i in (0, 1)}
        ok = not bad and len(h) == 1 and lines == {21}
        line = (f"{gate} {ptxt(qs, P)} K=3 lines={min(lines)} boxes={len(hs)} hash={hs['A'][0][0]} single={hs['A'][1][0]}")
        finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if ok else f" (hashes {sorted(h)}; " + "; ".join(bad)[:150] + ")"))
elif base_name == "C-V1F":
    qs, L, runs = a[0], a[1], [(a[2], "A"), (a[3], "B")]
    point_gate(L)
    P = params(qs, L)
    t = {f"tree {r}": v1_hash(run, r, "v1-tree") for run, r in runs}
    b = v1_hash(runs[0][0], "A", "v1-btree")
    ev += [f"V1-final {k}: {h} lines {n}" for k, (h, n) in t.items()] + [f"V1-final base (btree, box A): {b[0]} lines {b[1]}"]
    ok = len({h for h, _ in t.values()} | {b[0]}) == 1 and {n for _, n in t.values()} | {b[1]} == {21}
    line = f"{gate} {ptxt(qs, P)} lines={b[1]} tree={t['tree A'][0]} base={b[0]}"
    finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if ok else f" (tree B {t['tree B'][0]} lines {t['tree B'][1]})"))
elif base_name == "C-V6" and gate_l:
    qs, L, run = a[0], a[1], a[2]
    point_gate(L)
    P = params(qs, L)
    head = f"V6 q={qs} L={P[1]} R={P[2]} Rm={P[3]} mband={P[4]} "
    rx = re.compile(r"output mismatches (\d+), weight mismatches (\d+), flag/nres mismatches (\d+)")
    n = mis = 0
    for t in TYPES:
        for k in range(3):
            p = used(os.path.join(run, "gA", "out", f"v6-{t}-{k}.out"))
            last = [l for l in open(p) if l.startswith("V6 q=")][-1:] if os.path.isfile(p) else []
            m = rx.search(last[0]) if last else None
            if last and last[0].startswith(head) and f"types=['{t}']" in last[0] and m:
                n += 1
                mis += sum(int(x) for x in m.groups())
                ev.append(f"v6-{t}-{k}: {last[0].strip()[:200]}")
            else:
                ev.append(f"v6-{t}-{k}: no V6 line for this point and type")
    ok = n == 21 and mis == 0
    finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} {ptxt(qs, P)} samples={n} mismatches={mis}")
elif gate in ("C-V1", "C-V2", "C-V5r2", "C-V6"):
    vsdir, sums = a[0], a[1]
    snap = os.path.realpath(os.path.dirname(os.path.abspath(sums)))
    kit = sha(used(sums))[:8]
    bad, outs = [], []
    ssp = used(os.path.join(vsdir, "SNAPSHOT.txt"))
    ss = open(ssp).read().split() if os.path.isfile(ssp) else []
    if len(ss) != 5 or os.path.realpath(ss[1]) != snap or ss[4] != sha(sums):
        bad.append("VSDIR/SNAPSHOT.txt does not name this snapshot")
    rp = lambda x: os.path.realpath(x) if x.startswith("/") else x
    vr = [f"{snap}/vrun_r2.py"]

    def job(name, want, extra=0):
        """one runner job: (its output lines, or []); the command file must be the runner's command (cmd[1:])"""
        f = used(os.path.join(vsdir, name + ".txt"))
        c, g = used(f + ".cmd"), used(f + ".guard")
        cmd = open(c).read().split() if os.path.isfile(c) else []
        if len(cmd) != 1 + len(want) + extra or [rp(x) for x in cmd[1:1 + len(want)]] != [rp(x) for x in want]:
            bad.append(f"{name}: command {' '.join(cmd)[:160]} is not the runner's")
        if not (os.path.isfile(g) and "command exited 0" in open(g).read()):
            bad.append(f"{name}: its guard log does not end in 'command exited 0'")
        if os.path.isfile(f):
            outs.append(f)
            return [l.rstrip("\n") for l in open(f)]
        bad.append(f"{name}: no output")
        return []

    G3 = [(L, 3 * L // 2 - 1) for L in (8, 16, 24)]
    geoms = "geoms=8:11,16:23,24:35 eng=code_r2"
    if gate == "C-V1":
        ident = 0
        for L, R in G3:
            lines = job(f"V1_L{L}", [f"{snap}/kit/v1_battery_c104.sh", snap, str(L)], extra=1)
            m = re.fullmatch(rf"V1 q=0\.104 L={L} R={R} \(vrun_r2 T\): (\d)/7 types identical \(post3rc a == b == post3r\), "
                             r"(\d+) mismatches", lines[-1] if lines else "")
            if m and m.group(2) == "0":
                ident += int(m.group(1))
            else:
                bad.append(f"V1_L{L}: last line {(lines or ['none'])[-1][:120]}")
            outs.extend(sorted(os.path.join(vsdir, "v1", x) for x in os.listdir(os.path.join(vsdir, "v1"))
                               if x.startswith(f"v1_{L}_")) if os.path.isdir(os.path.join(vsdir, "v1")) else [])
        ok, body = not bad and ident == 21, f"types=7 identical={ident}/21"
    elif gate == "C-V2":
        trials = mism = 0
        for L, R in G3:
            lines = job(f"V2_L{L}", ["-I", "-B"] + vr + ["T", "v2_translate_r.py", "0.104", str(L), str(R), str(R), str(R + 1),
                                                         "10", "2102"])
            ms = [re.fullmatch(r"V2 mismatching trials: (\d+) of (\d+)", l) for l in lines]
            ms = [m for m in ms if m]
            if len(ms) == 1 and ms[0].group(2) == "10":
                mism += int(ms[0].group(1)); trials += int(ms[0].group(2))
            else:
                bad.append(f"V2_L{L}: no single 'V2 mismatching trials: n of 10' line")
        ok, body = not bad and trials == 30 and mism == 0, f"trials={trials} seed=2102 mismatching={mism}"
    elif gate == "C-V5r2":
        lines = job("V5r2", ["-I", "-B"] + vr + ["T", f"{snap}/kit/test_v5r2_c104.py"])
        wins = [l for l in lines if re.match(r"n=\d+ q=", l)]
        ws = [re.fullmatch(r"V5r2 worst (\S+) max \|P_r2 - P_nd\| (\S+)", l) for l in lines]
        ws = [m for m in ws if m]
        worst = ws[0].group(1) if len(ws) == 1 else "none"
        try:
            wv = float(worst)
        except ValueError:
            wv = float("inf")
        if not any(l.startswith("n=17 q=0.104 closed-left=0:") for l in wins):
            bad.append("no q = .104 window line")
        ev.append(f"windows: {wins}")
        ok, body = not bad and len(wins) == 6 and wv <= 1e-10, f"windows={len(wins)} worst={worst} tol=1e-10"
    else:
        dec = mis = 0
        rx = re.compile(r"V6 q=0\.104 L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) types=(\[[^]]*\]) samples/type=100: (\d+) decodes "
                        r"compared; output mismatches (\d+), weight mismatches (\d+), flag/nres mismatches (\d+)")
        todo = [("V6_L8", 8, 11, None)] + [(f"V6_L{L}_{t}", L, R, t) for L, R in G3[1:] for t in TYPES]
        for name, L, R, t in todo:
            lines = job(name, ["-I", "-B"] + vr + ["F", "v6_gauge_r.py", "0.104", str(L), str(R), str(R), str(R + 1), "100",
                                                   "6102"] + ([t] if t else []))
            ms = [rx.match(l) for l in lines]
            ms = [m for m in ms if m]
            want_types = str(TYPES) if t is None else str([t])
            if len(ms) == 1 and ms[0].group(1, 2, 3, 4) == (str(L), str(R), str(R), str(R + 1)) and ms[0].group(5) == want_types:
                dec += int(ms[0].group(6)); mis += sum(int(x) for x in ms[0].group(7, 8, 9))
            else:
                bad.append(f"{name}: no single V6 line for this point and these types")
        ok, body = not bad and dec == 6300 and mis == 0, f"types=7 decodes={dec} seed=6102 mismatches={mis}"
    lst = "".join(f"{sha(p)}  {os.path.relpath(p, vsdir)}\n" for p in sorted(set(outs)))
    ev.append("outputs:\n" + lst.rstrip("\n"))
    o16 = hashlib.sha256(lst.encode()).hexdigest()[:16]
    head = f"{gate} q=0.104 kit={kit} " + ("eng=code_r2" if gate == "C-V5r2" else geoms)
    finish(ok, ("PASS " if ok else "FAIL ") + f"{head} {body} outs={o16}" + ("" if ok else " (" + "; ".join(bad)[:200] + ")"))
elif gate == "C-V3":
    qs, VL, VN, run = a[0], int(a[1]), int(a[2]), a[3]
    VR = 3 * VL // 2 - 1
    rx = re.compile(r"V3 S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) n=1: event mismatches (\d+), "
                    r"window-output mismatches (\d+) \(of (\d+)\), bad (\d+)")
    n = em = wm = wins = 0
    bad = []
    for pre, rm, s0 in (("v3a", VR, 3110), ("v3b", VL - 1, 3130)):
        for k in range(VN):
            p = used(os.path.join(run, "gC", "out", f"{pre}-{k}.out"))
            ms = [rx.match(l) for l in open(p)] if os.path.isfile(p) else []
            ms = [m for m in ms if m]
            if len(ms) == 1 and ms[0].group(1, 2, 3, 4, 5) == (qs, str(VL), str(VR), str(rm), str(VR + 1)):
                n += 1
                em += int(ms[0].group(6)); wm += int(ms[0].group(7)); wins += int(ms[0].group(8))
                ev.append(f"{pre}-{k} (Rm {rm}, seed {s0 + k}): {ms[0].group(0)}")
            else:
                bad.append(f"{pre}-{k}")
    ok = n == 2 * VN and em == 0 and wm == 0
    line = (f"C-V3 q={qs} L={VL} R={VR} mband={VR + 1} eng=code_r2 runs={n} rm={VR},{VL - 1} seeds=3110-{3110 + VN - 1},"
            f"3130-{3130 + VN - 1} event_mismatches={em} window_mismatches={wm} windows={wins}")
    finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if ok else f" (no result line: {bad[:6]})" if bad else ""))
elif gate == "C-V4":
    qs, VL, VN, run = a[0], int(a[1]), int(a[2]), a[3]
    VR = 3 * VL // 2 - 1
    rx = re.compile(r"V4 S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) code 8x8 blocks, n=(\d+): block-event mismatches "
                    r"(\d+) of (\d+) \(bad \d+\); invalid full corrections (\d+) of (\d+)")
    n = bm = be = inv = 0
    found = 0
    for nm in ("v4-c0", "v4-c1"):
        p = used(os.path.join(run, "gC", "out", nm + ".out"))
        ms = [rx.match(l) for l in open(p)] if os.path.isfile(p) else []
        ms = [m for m in ms if m]
        if len(ms) == 1 and ms[0].group(1, 2, 3, 4, 5, 6) == (qs, str(VL), str(VR), str(VR), str(VR + 1), str(VN)):
            found += 1
            n += int(ms[0].group(6)); bm += int(ms[0].group(7)); be += int(ms[0].group(8)); inv += int(ms[0].group(9))
            ev.append(f"{nm}: {ms[0].group(0)}")
        else:
            ev.append(f"{nm}: no V4 line of this point")
    ok = found == 2 and bm == 0 and inv == 0
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-V4 q={qs} L={VL} R={VR} Rm={VR} mband={VR + 1} eng=code_r2 blocks=8x8 "
           f"samples={n} seeds=4102,4104 block_event_mismatches={bm} block_events={be} invalid={inv}")
elif gate in ("C-G1", "C-G2"):
    qs, L, run = a[0], int(a[1]), a[2]
    P = params(qs, L)
    p = used(os.path.join(run, "drvgate", "DRV_GATE.txt"))
    ls = [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    ev.extend(ls)
    m = re.fullmatch(rf"drv gate q={re.escape(qs)} L={L} R={P[2]} engine code_r2: equivalence (\d+)/(\d+), resume (\d+)/2, "
                     r".*: (PASS|FAIL)", ls[-1] if ls else "")
    if gate == "C-G1":
        ok = bool(m) and m.group(4) == "PASS" and m.group(1) == m.group(2) == "21"
        body = f"equivalence={m.group(1)}/{m.group(2)}" if m else "equivalence=none"
    else:
        ok = bool(m) and m.group(4) == "PASS" and m.group(3) == "2"
        body = f"resume={m.group(3)}/2" if m else "resume=none"
    finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} {ptxt(qs, P)} {body}"
           + ("" if ok or not m else f" (the driver gate: {m.group(4)})"))
elif gate == "C-G3":
    SL, SC, SN, run = int(a[0]), int(a[1]), int(a[2]), a[3]
    SR = 3 * SL // 2 - 1
    p = used(os.path.join(run, "stallgate", "STALL_GATE.txt"))
    ls = [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    ev.extend(ls)
    m = re.fullmatch(rf"stall gate V4 q=0\.102 L={SL} R={SR} seed 9412404 cap {SC}s: code_r2 \d+/{SN} done, nd_kw_c \d+/{SN} "
                     r"done; .*code_r2 allowed: (yes|no)", ls[-1] if ls else "")
    ok = bool(m) and m.group(1) == "yes"
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-G3 q=0.102 L={SL} R={SR} Rm={SR} mband={SR + 1} seed=9412404 cap={SC} n={SN} "
           f"code_r2_allowed={m.group(1) if m else 'none'}")
elif gate == "C-G8":
    g8, sums = a[0], a[1]
    kit = sha(used(sums))[:8]
    rows = [l.rstrip("\n").split("\t") for l in open(used(os.path.join(g8, "g8_summary.tsv"))) if l.strip()]
    hdr = [r for r in rows if r[0] == "#snapshot"]
    tab = {r[0]: dict(x.split("=", 1) for x in r[1:]) for r in rows if not r[0].startswith("#")}
    ev += ["\t".join(r) for r in rows]
    want = {"ok": dict(exits="0 0 0 0", lines="4", stall="0", kf_rows="0", kf_files="0"),
            "F1": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F2": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F2b": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F3": dict(exits="0 0 0 0", stall="3", kf_rows="0", kf_files="0", stall_limit="yes")}
    stop = all(c in tab and all(tab[c].get(k) == v for k, v in w.items()) for c, w in want.items())
    k = tab.get("kill", {})
    kill = (int(k.get("sample_wd", 0)) >= 1 and int(k.get("rerun_wd", 0)) >= 1 and int(k.get("job_wd", 0)) >= 1
            and k.get("stall") == k.get("stall_want") and k.get("kf_rows") == "0" and k.get("units_left") == "0")
    hdr_ok = bool(hdr) and len(hdr[0]) > 1 and hdr[0][1] == f"sha256={sha(sums)}"
    ok = stop and kill and hdr_ok
    line = f"C-G8 kit={kit} stop={'ok' if stop else 'FAIL'} kill={'ok' if kill else 'FAIL'}"
    finish(ok, ("PASS " if ok else "FAIL ") + line + ("" if hdr_ok else " (the summary names another snapshot)"))
elif gate == "C-KITTEST":
    rows, sums = summary(a[0]), a[1]
    kit = sha(used(sums))[:8]
    hdr = [r for r in rows if r[0] == "#snapshot"]
    steps = [r for r in rows if not r[0].startswith("#")]
    nok = sum(1 for r in steps if len(r) == 3 and r[1] == "0" and r[2] == "ok")
    hdr_ok = bool(hdr) and len(hdr[0]) > 1 and hdr[0][1] == f"sha256={sha(sums)}"
    ok = hdr_ok and steps and nok == len(steps)
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-KITTEST kit={kit} steps={nok}/{len(steps)}"
           + ("" if hdr_ok else " (the summary names another snapshot)"))
elif gate == "C-LOOKTEST":
    rows, lp, fin = summary(a[0]), a[1], json.load(open(used(a[2])))
    look8 = sha(used(lp))[:8]
    row = lambda r: ",".join(str(x["n"]) for x in fin["looks"][r]) + ":" + ",".join(str(x["c"]) for x in fin["looks"][r])
    sizes = f"bulk={row('bulk')} edge={row('L0')}"
    assert all(fin["looks"][t] == fin["looks"]["L0"] for t in TYPES[1:]), "the edge types' looks differ"
    hl = [r for r in rows if r[0] == "#look"]
    hs = [r for r in rows if r[0] == "#sizes"]
    cases = [r for r in rows if not r[0].startswith("#")]
    nok = sum(1 for r in cases if len(r) == 2 and r[1] == "ok")
    look_ok = bool(hl) and hl[0][1] == f"sha256={sha(lp)}" and fin["programs"]["look"]["sha256"] == sha(lp)
    size_ok = bool(hs) and hs[0][1] == sizes
    ok = look_ok and size_ok and cases and nok == len(cases)
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-LOOKTEST look={look8} {sizes} cases={nok}/{len(cases)}"
           + ("" if look_ok and size_ok else " (the summary names another look program or other sizes)"))
else:
    print("unknown gate", gate)
    sys.exit(2)
