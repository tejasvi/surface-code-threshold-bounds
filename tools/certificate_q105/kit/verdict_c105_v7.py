"""v7 = kit/verdict_c105_v6.py (REDACTED_SHA) with C-KITTEST reading kit/kittest_c105_v3.sh's summary (REDACTED_NAME's final list v6:
keeper test k8; test_an_cert_c105_v3.py): the kit manifest must list kittest_c105_v3.sh in place of kittest_c105_v2.sh.
Nothing else changed (REDACTED_NAME desk, written by successor REDACTED_NAME). The text of v6 follows.
v6 = kit/verdict_c105_v5.py (REDACTED_SHA) with C-KITTEST and C-LOOKTEST on the dealing-order kit (REDACTED_NAME's RULING REDACTED_SHA m5
rule (b); REDACTED_NAME's KITTEST_N 9; REDACTED_NAME desk, written by successor REDACTED_NAME): C-KITTEST reads kit/kittest_c105_v2.sh's summary; the
kit manifest must list kittest_c105_v2.sh, looktest_c105_v2.py and the main programs make_c105_jobs, assign_c105, look_c105_v2,
merge_c105 and an_cert_c105_v2; the steps must be exactly frames, queue, flow, rehome, merge, an_cert, looks, gen, keeper
(steps=9). C-LOOKTEST reads kit/looktest_c105_v2.py's summary; "look sha256=" is the kit manifest's look_c105_v2.py; scenarios
A-G all ok (scenarios=7 ok=7). Every other gate is v5's. The text of v5 follows (its C-KITTEST and C-LOOKTEST paragraphs are
v5's forms).
v5 = kit/verdict_c105_v4.py (REDACTED_SHA) with C-V5r2's side part on frames L (targets L0,L1,L2,bulk) and R (targets R0)
at (L:R:Rm) 5:6:6 and 5:6:4, every pair once, seed 5102 (REDACTED_NAME's R-frame pair; REDACTED_NAME's form of 2026-11-28; REDACTED_NAME desk, written
by successor REDACTED_NAME). v4 = kit/verdict_c105_v3.py (REDACTED_SHA) with REDACTED_NAME's final forms for rows 5, 8, 9 (pin=, row 8 boxA/boxB). v3 = kit/verdict_c105_v2.py (REDACTED_SHA) with part 3 (rows 5, 8, 9). v2 = kit/verdict_c105.py (REDACTED_SHA) with part 2 (rows 6, 7, 11-15) appended. Verdict lines of the q = .105 certificate's launch gates owned by REDACTED_NAME's desk (REDACTED_NAME's REG_q105 Sec. 8, TEMPLATE v4
REDACTED_SHA, rows 6, 7, 11-18 and 20; row 21 is box_gates_c105.py's), made on REDACTED_NAME from raw outputs, never from a summary
someone typed (REDACTED_NAME desk, written by successor REDACTED_NAME; the pattern of q = .104's kit/verdict_c104.py). Writes
OUT/<GATE>.txt (one line: "PASS <GATE> ..." in the form agreed with REDACTED_NAME, or "FAIL <GATE> ..." naming what failed) and
OUT/<GATE>.evidence.txt (every input with its sha256 and the numbers behind the line); both must not exist. Exit 0 for a
PASS line, 3 for a FAIL line. KIT8 = the sha8 of the snapshot's SHA256SUMS (code_c105/, frozen by the kit manifest).
  C-KITTEST SUMMARY SNAP_SUMS KIT_MANIFEST   kit/kittest_c105.sh's summary: "#snapshot sha256=" must be SNAP_SUMS's; every
        "#file sha256=<h> <path>" whose path the kit manifest lists must have its sha256, and the manifest must list
        kittest_c105.sh, looktest_c105.py and the main programs make_c105_jobs, assign_c105, look_c105, merge_c105 and
        an_cert_c105; the steps must be exactly frames, queue, flow, merge, an_cert, looks, gen, keeper, each rc 0 and ok;
        line "C-KITTEST kit=<KIT8> steps=<n> ok=<n> multi_target=ok curtailed=ok sealed=ok" (multi-target: flow, an_cert,
        looks; curtailed: flow, looks; sealed: merge, looks).
  C-LOOKTEST SUMMARY DESIGN DECIDE_OUT SNAP_SUMS KIT_MANIFEST   kit/looktest_c105.py's summary on DESIGN (made by
        kit/look_design_c105.py, or a FINAL): "#final sha256=" is DESIGN's, "look sha256=" and "make sha256=" are the kit
        manifest's look_c105.py and make_c105_jobs.py; DESIGN's L, R, levels, n, looks and c_j equal those read here from
        DECIDE_OUT's binding DECISION line and its level line; scenarios A-F all ok; line "C-LOOKTEST kit=<KIT8>
        look=<sha8> L=<L> levels=<LV> n=<n_bulk>,<n_edge> c_bulk=<c1,c2,c3> c_edge=<c1,c2,c3> scenarios=6 ok=6".
  C-SEED RECORD DECIDE_OUT   ops/seed_draw_c105.py's record: the last draw is seed_base with no overlap, every earlier draw
        had one; the three kinds' blocks seed_base + 10^6 x i_k + 0 .. N_k - 1 (N_k = n_max / 40 from DECIDE_OUT: bulk,
        L, R = edge) are re-checked here against every known range (the seed ledger rows, seed_audit_c2.py's ranges, the
        q = .104 and C2 blocks from their FINALs); line "C-SEED q=0.105 base=<B> block=<B>..<hi> formula=<B>+1000000xkind
        +chunk kinds=3 chunks=<N> draws=<k> record=<sha8> ranges=<m> disjoint".
  C-FREEZE REG_MAN KIT_MAN CLEAN   each manifest's .ots is an OpenTimestamps version-1 sha256 proof of exactly that
        manifest; every listed file is at its sha256; REG_MAN lists one REG_q105_v<N>.md; C-LEAN's verdict CLEAN starts
        "PASS C-LEAN " and each value of its commit=, theorem_b= and theorem_t= tokens (at least one) occurs in that REG
        text (Sec. 1's citation); line "C-FREEZE reg_manifest=<sha8> reg_ots=ok kit_manifest=<sha8> kit_ots=ok
        lean=<sha8 of CLEAN>".
  Part 2 (rows 6, 7, 11-15; each runner writes DIR/SNAPSHOT.txt = "snapshot sha256=<SNAP_SUMS sha256>"):
  C-V1 | C-V2 | C-V5r2 | C-V6 VSDIR SIDEDIR SNAP_SUMS   the q = .105 V-suite on the snapshot: VSDIR/<job>.txt with its .cmd
        (naming the snapshot) and .guard ("command exited 0"); jobs V1_L8/16/24 ("V1 q=0.105 L= R= (vrun_r2 T): n/7 types
        identical ..., m mismatches"), V2_L8/16/24 ("V2 mismatching trials: n of 10"), V5r2 (six "n=.. q=" window lines,
        one of q 0.105 at n=17, and "V5r2 worst W max |P_r2 - P_nd| .."), V6_L8 and V6_L16/24_<type> (q = .104's V6 line
        at q 0.105); the side parts from SIDEDIR/*.out, REDACTED_NAME's s1drv/v*_side.py result lines: V2-side and V6-side over
        frames L, R and bulk, V5r2-side on frames L (L0,L1,L2,bulk) and R (R0) at (L:R:Rm) 5:6:6 and 5:6:4 (v5), all at q 0.105, every mismatch 0, side worst <= 1e-10;
        outs = 16 hex of the sha256 of the sorted "sha256  path" list of the files read.
  C-V3 | C-V4 VL VN RUN_C SIDEDIR SNAP_SUMS   the box session's gC/out/v3a-<k>.out and v3b-<k>.out (Rm R and L - 1) and
        v4-c0.out, v4-c1.out (q = .104's V3 / V4 lines at q 0.105 and (VL, 1.5VL - 1)), RUN_C/SNAPSHOT.txt, and the V3-side
        (frames L and R) or V4-side lines of SIDEDIR/*.out; every mismatch and invalid count 0.
  C-S1-G1 | C-S1-G2 | C-S1-G3 CMPDIR SNAP_SUMS   the S1 identity gate in REDACTED_NAME/S/gate_s1_2a.py's form on the snapshot:
        CMPDIR/plan_g0.json and plan_g1.json (draws with "set"; q 0.105 at (16, 23) and (24, 35)), cmp_g0.out and cmp_g1.out
        (its compare output: every target present on both sides, "K1 geo N: PASS (0 mismatches)"); sets 0+1 = G1 (800
        draws), 2+3 = G2 (1,120 draws), 4 = G3 (400 draws) over both geometries.
  C-S1-B1 L B1DIR SNAP_SUMS   the same at (L, 1.5L - 1) from B1DIR/plan_b1.json and cmp_b1.out: 40 side draws (sets 0+1),
        subset draws (sets 2+3, at least 1), 10 bulk-only draws (set 4), 0 mismatches.
  C-S1-B2@<kind> L RESDIR   the C-G6 rule per frame kind on s1drv records: RESDIR/b2_bulk-only.jsonl (kind bulk) or
        b2_<kind>-full, -riderless and -union.jsonl (kind L or R: the full list, the list without bulk, another subset),
        3 records each of q 0.105, (L, 1.5L - 1), eng code_r2, no stall line; memorymax = ceil(1.25 x the largest maxrss_mb
        / 1024); t_pw_s = the largest job kind's mean t_pw.
  C-S1-K2 L NW RESDIR   RESDIR/k2_<side>_frame.jsonl (full side frames) and k2_<type>.jsonl (single-type records of the
        seven types) at production load NW: the ratio per side = the frame's mean t_pw / the sum of its four targets' mean
        single-type t_pw; PASS iff both <= 0.75; reprice = yes if a ratio > 0.55 or a frame's peak > 1.20 x L1's.
  C-G1 | C-G2 L RUN_C   RUN_C/drvgate/DRV_GATE.txt's last line "drv gate q=0.105 L= R= engine code_r2 kind frames:
        equivalence a/b, resume c/2, ...: PASS" (C-G1: a = b > 0; C-G2: c = 2).
  C-G3 SL SC SN RUN_C   as q = .104 (the stall gate at q = 0.102).
  C-G8 G8DIR SNAP_SUMS   as q = .104 (g8_summary.tsv: the cases ok, F1, F2, F2b, F3 and kill); line "C-G8 kit=<KIT8>
        g8=kit_fault_stop steps=6 ok=<n>".
  Part 3 (rows 5, 8, 9 at the registered point; kit/gs105/keq_v1f_v6_c105.sh's RUN/out/ layout; REDACTED_NAME's final forms with
  pin= = the sha8 of the final pin's manifest PIN_SUMS, every file of which must be in the snapshot SNAP_SUMS at its sha256,
  and every run folder's SNAPSHOT.txt must name SNAP_SUMS):
  C-KEQ@<L> L S0 RUN_A RUN_B PIN_SUMS SNAP_SUMS   cd3-<t> (K 3) and cd1-<t> (K 1), 3 records each in the design on seed
        S0 + 1000 x type index, on both boxes: PASS iff the four record hashes (without t_pw and maxrss_mb) are one and 21
        lines each; line "... eng=code_r2 pin=<8> K=3,1 lines=21 boxes=2 hash=<16> single=<16>".
  C-V1F@<L> L RUN_A RUN_B PIN_SUMS SNAP_SUMS   V1-final on the tree (v1-tree-<j>.v1, 7 processes) on both boxes: PASS iff one
        hash, 21 lines each; line "... pin=<8> lines=21 boxes=2 boxA=<16> boxB=<16> base=<16|none>" (base = the k8f base
        tree's hash on box A, recorded, not required).
  C-V6@<L> L RUN_A PIN_SUMS SNAP_SUMS   v6-<t>-<k>.out, k = 0, 1, 2: PASS iff 21 samples with this point and type and 0
        output, weight and flag/nres mismatches; line "... pin=<8> samples=21 mismatches=0".
usage: verdict_c105.py GATE OUT ARG..."""
import sys, os, re, json, math, hashlib
from fractions import Fraction

TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
OTS_MAGIC = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94"
SUB = "REDACTED_PATH"
if len(sys.argv) < 3:
    print(__doc__.rsplit("usage: ", 1)[1]); sys.exit(2)
gate, out, a = sys.argv[1], sys.argv[2], sys.argv[3:]
ev = []                                                        # evidence lines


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


def fail(why):
    finish(False, f"FAIL {gate} {why}")


def ots_digest(p):
    o = open(p, "rb").read() if os.path.isfile(p) else b""
    return o[33:65].hex() if o[:31] == OTS_MAGIC and o[31:33] == b"\x01\x08" and len(o) >= 65 else "none"


def manifest(p):
    """sha256sum-form manifest of absolute paths -> {path: sha}"""
    km = {}
    for l in open(used(p)):
        if l.strip():
            h, q = l.rstrip("\n").split(None, 1)
            km[q.lstrip("*")] = h
    return km


def decide(p):
    """rule v7's binding DECISION line and its level line: L, R, levels, n, looks, c (as gen_c105_final_v4.py reads them)"""
    lines = [l.rstrip("\n") for l in open(used(p))]
    nb = [l for l in lines if l.strip()]
    m = re.fullmatch(r"DECISION: L = (\d+), bulk n = (\d+), edge n = (\d+), risk [0-9.]+, worst case \$[0-9,]+, total "
                     r"\$[0-9,]+ <= \$14,000 \(levels (M3c|M3c-off)\)", nb[-1] if nb else "")
    if not m:
        fail("the decision output's last line is not a binding DECISION")
    lv = m[4]
    lvl = [l for l in lines if l.startswith(f"  {lv}: L ")]
    m2 = re.match(rf"  {re.escape(lv)}: L (\d+) \(R (\d+)\), bulk n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\), "
                  rf"edge n (\d+) \(looks \[([0-9, ]+)\], c \[([-0-9, ]+)\]\); ", lvl[0]) if len(lvl) == 1 else None
    if not m2 or (m2[1], m2[3], m2[6]) != (m[1], m[2], m[3]):
        fail("no level line of the DECISION's level set")
    iv = lambda s: [int(x) for x in s.split(",")]  # noqa: E731
    return dict(L=int(m[1]), R=int(m2[2]), levels=lv, n_bulk=int(m[2]), n_edge=int(m[3]), looks_b=iv(m2[4]), c_b=iv(m2[5]),
                looks_e=iv(m2[7]), c_e=iv(m2[8]), line=nb[-1])


def known_ranges():
    """every known seed range, from the same sources as ops/seed_draw_c105.py (re-collected here)"""
    num = lambda s: int(s.replace(",", ""))  # noqa: E731
    rs = []
    for line in open(used(f"{SUB}/REDACTED_NAME/SEED_LEDGER.md")):
        m = re.match(r"^\|\s*([\d,]{9,})\s*\|\s*([\d,]{9,})\s*\|", line)
        if m:
            rs.append((num(m[1]), num(m[2]), "REDACTED_NAME/SEED_LEDGER.md: " + line.strip()[:60]))
    rs += [(9_796_000_000, 9_797_999_999, "S1 phase-2a gate"), (9_961_000_000, 9_961_006_000, "C2 gate session"),
           (9_810_000_000, 9_813_000_000, "margin study m103"), (9_640_000_000, 9_647_999_999, "q = .104 pilot"),
           (9_605_000_000, 9_605_999_999, "q = .104 gate session block")]
    f104 = json.load(open(used(f"{SUB}/REDACTED_NAME/cert104/c104/prereg_c104/pw_s3_c104_FINAL.json")))
    rs.append((int(f104["seed_base"]), int(f104["seed_base"]) + 7_000_000, "q = .104 certificate block"))
    f2 = json.load(open(used(f"{SUB}/REDACTED_NAME/cert105/prereg_c2/pw_s3_c2_FINAL.json")))
    rs.append((int(f2["seed_base"]), int(f2["seed_base"]) + int(f2["seed_step_type"]) * 6 + max(f2["chunks"].values()) - 1,
               "C2 block"))
    return rs


def nmax(n):
    return 160 * math.ceil(Fraction(5 * n, 4) / 160)


if gate == "C-KITTEST":
    summ, ss, kman = a
    km = manifest(kman)
    kit8 = sha(used(ss))[:8]
    rows = [l.rstrip("\n") for l in open(used(summ))]
    if not rows or rows[0] != f"#snapshot sha256={sha(ss)}":
        fail(f"the summary is not of snapshot {kit8}")
    files = {}
    for l in rows:
        m = re.fullmatch(r"#file sha256=([0-9a-f]{64}) (/\S+)", l)
        if m:
            files[m[2]] = m[1]
    need = [p for p in km if re.search(r"/(kittest_c105_v3\.sh|looktest_c105_v2\.py|c105_q/(make_c105_jobs|assign_c105|look_c105_v2|"
                                       r"merge_c105|an_cert_c105_v2)\.py)$", p)]
    if len(need) != 7:
        fail(f"the kit manifest lists {len(need)} of the 7 C-KITTEST programs")
    bad = [p for p in files if p in km and km[p] != files[p]] + [p for p in need if p not in files]
    ev.extend(f"file {files.get(p, 'not run')[:16]} {p} (manifest {km.get(p, 'unlisted')[:16]})" for p in sorted(set(files) | set(need)))
    if bad:
        fail("files not at the kit manifest's sha256 or not run: " + " ".join(os.path.basename(p) for p in bad[:5]))
    steps = [l.split("\t") for l in rows if "\t" in l]
    want = ["frames", "queue", "flow", "rehome", "merge", "an_cert", "looks", "gen", "keeper"]
    st = {s[0]: s for s in steps}
    if [s[0] for s in steps] != want or any(s[1:] != ["0", "ok"] for s in steps) or rows[-1] != f"KITTEST {len(want)}/{len(want)} ok":
        fail("steps: " + " ".join(f"{s[0]}:{'/'.join(s[1:])}" for s in steps))
    finish(True, f"PASS C-KITTEST kit={kit8} steps={len(want)} ok={len(want)} multi_target=ok curtailed=ok sealed=ok")

if gate == "C-LOOKTEST":
    summ, design, dec, ss, kman = a
    km = manifest(kman)
    kit8 = sha(used(ss))[:8]
    look = [h for p, h in km.items() if p.endswith("/c105_q/look_c105_v2.py")]
    make = [h for p, h in km.items() if p.endswith("/c105_q/make_c105_jobs.py")]
    if len(look) != 1 or len(make) != 1:
        fail("the kit manifest does not list look_c105_v2.py and make_c105_jobs.py once each")
    rows = [l.rstrip("\n") for l in open(used(summ))]
    hm = re.match(r"#final sha256=([0-9a-f]{64}) look sha256=([0-9a-f]{64}) make sha256=([0-9a-f]{64})", rows[0] if rows else "")
    if not hm or hm[1] != sha(used(design)) or hm[2] != look[0] or hm[3] != make[0]:
        fail("the summary is not of this design and the kit manifest's look and job-list programs")
    D = json.load(open(design))
    z = decide(dec)
    c = lambda t: [int(x["c"]) for x in sorted(D["looks"][t], key=lambda x: int(x["j"]))]  # noqa: E731
    nj = lambda t: [int(x["n"]) for x in sorted(D["looks"][t], key=lambda x: int(x["j"]))]  # noqa: E731
    same = (D["L"], D["R"], D.get("levels"), D["n"]["bulk"], D["n"]["L0"]) == (z["L"], z["R"], z["levels"], z["n_bulk"], z["n_edge"])
    same &= nj("bulk") == z["looks_b"] and c("bulk") == z["c_b"] and all(nj(t) == z["looks_e"] and c(t) == z["c_e"] for t in TYPES[1:])
    same &= z["looks_b"][-1] == nmax(z["n_bulk"]) and z["looks_e"][-1] == nmax(z["n_edge"])
    if not same:
        fail("the design's sizes, levels or c_j are not the decision output's")
    sc = [l.split("\t") for l in rows if "\t" in l]
    ev.extend("scenario " + " ".join(s) for s in sc)
    if [s[0] for s in sc] != list("ABCDEFG") or any(s[1] != "ok" for s in sc):
        fail("scenarios: " + " ".join(f"{s[0]}:{s[1]}" for s in sc))
    cs = lambda v: ",".join(str(x) for x in v)  # noqa: E731
    finish(True, f"PASS C-LOOKTEST kit={kit8} look={look[0][:8]} L={z['L']} levels={z['levels']} n={z['n_bulk']},{z['n_edge']} "
                 f"c_bulk={cs(z['c_b'])} c_edge={cs(z['c_e'])} scenarios=7 ok=7")

if gate == "C-SEED":
    rec_p, dec = a
    R = json.load(open(used(rec_p)))
    B, dr = R.get("seed_base"), R.get("draws") or []
    if type(B) is not int or not dr or dr[-1].get("value") != B or dr[-1].get("overlaps") or any(not d.get("overlaps") for d in dr[:-1]):
        fail("the record's draws do not end in seed_base with every earlier draw overlapping")
    if (B - 7) % 1000 or not 0 <= (B - 7) // 1000 < 2 ** 52:
        fail("seed_base is not randbits(52) x 1000 + 7")
    z = decide(dec)
    N = {"bulk": nmax(z["n_bulk"]) // 40, "L": nmax(z["n_edge"]) // 40, "R": nmax(z["n_edge"]) // 40}
    blocks = [(B + 1_000_000 * i, B + 1_000_000 * i + N[k] - 1, k) for i, k in enumerate(("bulk", "L", "R"))]
    rs = known_ranges()
    over = [(r, b) for r in rs for b in blocks if not (b[1] < r[0] or r[1] < b[0])]
    ev.extend(f"range {r[0]}..{r[1]} {r[2]}" for r in rs)
    ev.extend(f"block {b[2]} {b[0]}..{b[1]}" for b in blocks)
    if over:
        fail("block overlaps " + "; ".join(f"{r[0]}..{r[1]} ({r[2]})" for r, _ in over[:3]))
    finish(True, f"PASS C-SEED q=0.105 base={B} block={B}..{blocks[-1][1]} formula={B}+1000000xkind+chunk kinds=3 "
                 f"chunks={sum(N.values())} draws={len(dr)} record={sha(rec_p)[:8]} ranges={len(rs)} disjoint")

if gate == "C-FREEZE":
    rman, kman, clean = a
    st = {}
    for nm, p in (("reg", rman), ("kit", kman)):
        d = ots_digest(used(p + ".ots"))
        mf = manifest(p)
        moved = [q for q, h in mf.items() if not os.path.isfile(q) or sha(q) != h]
        st[nm] = (d == sha(p), moved, mf)
        ev.append(f"{nm} manifest {sha(p)} ots digest {d}; {len(mf)} files, moved {len(moved)}")
        if d != sha(p) or moved:
            fail(f"the {nm} manifest's OTS proof is not of it, or files moved: {[os.path.basename(q) for q in moved[:3]]}")
    rt = [q for q in st["reg"][2] if re.search(r"/REG_q105_v\d+\.md$", q)]
    if len(rt) != 1:
        fail(f"the REG manifest lists {len(rt)} REG_q105 texts")
    cl = open(used(clean)).readline().rstrip("\n")
    toks = dict(re.findall(r" (commit|theorem_b|theorem_t)=(\S+)", cl))
    text = open(rt[0]).read()
    if not cl.startswith("PASS C-LEAN ") or not toks or any(v not in text for v in toks.values()):
        fail("C-LEAN's verdict is not a PASS naming a commit or theorem that the REG text cites")
    finish(True, f"PASS C-FREEZE reg_manifest={sha(rman)[:8]} reg_ots=ok kit_manifest={sha(kman)[:8]} kit_ots=ok "
                 f"lean={sha(clean)[:8]}")

# ---- part 2: rows 6, 7 and 11-15 (raw layouts in the docstring; runners write SNAPSHOT.txt = "snapshot sha256=<hex>")
import glob

Q5 = "0.105"


def snap_named(d, ss):
    p = used(os.path.join(d, "SNAPSHOT.txt"))
    return os.path.isfile(p) and open(p).read().split() == ["snapshot", f"sha256={sha(ss)}"]


def outs16(files, root):
    lst = "".join(f"{sha(p)}  {os.path.relpath(p, root)}\n" for p in sorted(set(files)))
    ev.append("outputs:\n" + lst.rstrip("\n"))
    return hashlib.sha256(lst.encode()).hexdigest()[:16]


SIDE_RX = {
    "V2": r"V2-side q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) frame=(\w+) targets=(\S+) seed=(\d+): mismatching trials "
          r"(\d+) of (\d+)",
    "V3": r"V3-side S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) frame=(\w+) targets=(\S+) n=(\d+) seed=(\d+): event "
          r"mismatches (\d+), window-output mismatches (\d+) \(of (\d+)\), bad (\d+)",
    "V4": r"V4-side S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) code (\d+)x(\d+) blocks, frames L and R, n=(\d+) "
          r"seed=(\d+): block-event mismatches (\d+) of (\d+) \(bad (\d+)\); invalid full corrections (\d+) of (\d+)",
    "V5r2": r"V5r2-side q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) frame=(\w+) targets=(\S+) samples=(\d+) seed=(\d+): "
            r"windows (\d+), edges (\d+), worst (\S+) \(tol 1e-10\)",
    "V6": r"V6-side q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) frame=(\w+) targets=(\S+) samples=(\d+) seed=(\d+): (\d+) "
          r"decodes compared; output mismatches (\d+), weight mismatches (\d+), flag/nres mismatches (\d+);.*"}


def side_lines(sdir, kind):
    """every result line of one side-frame variant (REDACTED_NAME's s1drv/v*_side.py) in SDIR/*.out, and the files read"""
    got, files = [], []
    for p in sorted(glob.glob(os.path.join(sdir, "*.out"))):
        ms = [re.fullmatch(SIDE_RX[kind], l.rstrip("\n")) for l in open(used(p))]
        ms = [m.groups() for m in ms if m]
        if ms:
            files.append(p)
            got += ms
    ev.extend(f"{kind}-side: " + " ".join(g) for g in got)
    return got, files


def job_lines(vsdir, name, snap, bad):
    """one V-suite job of the q = .105 runner: VSDIR/NAME.txt, its .cmd naming the snapshot and its .guard ending well"""
    f = used(os.path.join(vsdir, name + ".txt"))
    c, g = used(f + ".cmd"), used(f + ".guard")
    if not (os.path.isfile(c) and f"{snap}/" in open(c).read()):
        bad.append(f"{name}: its command does not run the snapshot")
    if not (os.path.isfile(g) and "command exited 0" in open(g).read()):
        bad.append(f"{name}: its guard log does not end in 'command exited 0'")
    if not os.path.isfile(f):
        bad.append(f"{name}: no output")
        return [], []
    return [l.rstrip("\n") for l in open(f)], [f]


G3V = [(8, 11), (16, 23), (24, 35)]

if gate in ("C-V1", "C-V2", "C-V5r2", "C-V6"):
    vsdir, sdir, ss = a
    snap = os.path.realpath(os.path.dirname(os.path.abspath(ss)))
    kit8 = sha(used(ss))[:8]
    bad, files = [], []
    if not snap_named(vsdir, ss):
        bad.append("VSDIR/SNAPSHOT.txt does not name this snapshot")
    side = ""
    if gate == "C-V1":
        ident = 0
        for L, R in G3V:
            ls, fs = job_lines(vsdir, f"V1_L{L}", snap, bad)
            files += fs
            m = re.fullmatch(rf"V1 q=0\.105 L={L} R={R} \(vrun_r2 T\): (\d)/7 types identical \(post3rc a == b == post3r\), "
                             r"(\d+) mismatches", ls[-1] if ls else "")
            if m and m[2] == "0":
                ident += int(m[1])
            else:
                bad.append(f"V1_L{L}: last line {(ls or ['none'])[-1][:100]}")
        ok, body = not bad and ident == 21, f"types=7 identical={ident}/21"
    elif gate == "C-V2":
        trials = mism = 0
        for L, R in G3V:
            ls, fs = job_lines(vsdir, f"V2_L{L}", snap, bad)
            files += fs
            ms = [m for m in (re.fullmatch(r"V2 mismatching trials: (\d+) of (\d+)", l) for l in ls) if m]
            if len(ms) == 1 and ms[0][2] == "10":
                mism += int(ms[0][1]); trials += int(ms[0][2])
            else:
                bad.append(f"V2_L{L}: no single 'V2 mismatching trials: n of 10' line")
        sl, sf = side_lines(sdir, "V2")
        files += sf
        st, sm = sum(int(g[9]) for g in sl), sum(int(g[8]) for g in sl)
        if {g[5] for g in sl} != {"L", "R", "bulk"} or any(g[0] != Q5 for g in sl) or st == 0:
            bad.append("the V2 side lines do not cover frames L, R and bulk at q 0.105")
        ok = not bad and trials == 30 and mism == 0 and sm == 0
        body = f"trials={trials} seed=2102 mismatching={mism} side=L,R,bulk side_trials={st} side_mismatching={sm}"
    elif gate == "C-V5r2":
        ls, fs = job_lines(vsdir, "V5r2", snap, bad)
        files += fs
        wins = [l for l in ls if re.match(r"n=\d+ q=", l)]
        ws = [m for m in (re.fullmatch(r"V5r2 worst (\S+) max \|P_r2 - P_nd\| (\S+)", l) for l in ls) if m]
        worst = ws[0][1] if len(ws) == 1 else "none"
        try:
            wv = float(worst)
        except ValueError:
            wv = float("inf")
        if not any(l.startswith("n=17 q=0.105 ") for l in wins):
            bad.append("no q = .105 window line")
        sl, sf = side_lines(sdir, "V5r2")
        files += sf
        geo = sorted(f"{g[5]}{g[1]}:{g[2]}:{g[3]}" for g in sl)
        sw, sv = sum(int(g[9]) for g in sl), max((float(g[11]) for g in sl), default=float("inf"))
        want = {"L5:6:6": "L0,L1,L2,bulk", "L5:6:4": "L0,L1,L2,bulk", "R5:6:6": "R0", "R5:6:4": "R0"}   # v5: frames L and R
        if geo != sorted(want) or any(g[0] != Q5 or g[6] != want[f"{g[5]}{g[1]}:{g[2]}:{g[3]}"] or g[8] != "5102" for g in sl):
            bad.append(f"the V5r2 side pairs {geo} are not L5:6:6, L5:6:4 (targets L0,L1,L2,bulk) and R5:6:6, R5:6:4 (targets R0), "
                       "each once, at q 0.105 with seed 5102")
        ok = not bad and len(wins) == 6 and wv <= 1e-10 and sv <= 1e-10
        body = (f"windows={len(wins)} worst={worst} tol=1e-10 side=L5:6:6,L5:6:4,R5:6:6,R5:6:4 side_windows={sw} "
                f"side_worst={max((g[11] for g in sl), key=float, default='none')}")
    else:
        dec = mis = 0
        rx = re.compile(r"V6 q=0\.105 L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) types=(\[[^]]*\]) samples/type=100: (\d+) decodes "
                        r"compared; output mismatches (\d+), weight mismatches (\d+), flag/nres mismatches (\d+)")
        for name, L, R, t in [("V6_L8", 8, 11, None)] + [(f"V6_L{L}_{t}", L, R, t) for L, R in G3V[1:] for t in TYPES]:
            ls, fs = job_lines(vsdir, name, snap, bad)
            files += fs
            ms = [m for m in (rx.match(l) for l in ls) if m]
            if len(ms) == 1 and ms[0].group(1, 2, 3, 4) == (str(L), str(R), str(R), str(R + 1)) and \
                    ms[0][5] == (str(TYPES) if t is None else str([t])):
                dec += int(ms[0][6]); mis += sum(int(x) for x in ms[0].group(7, 8, 9))
            else:
                bad.append(f"{name}: no single V6 line for this point and these types")
        sl, sf = side_lines(sdir, "V6")
        files += sf
        sd, sm = sum(int(g[9]) for g in sl), sum(int(g[10]) + int(g[11]) + int(g[12]) for g in sl)
        if {g[5] for g in sl} != {"L", "R", "bulk"} or any(g[0] != Q5 for g in sl) or sd == 0:
            bad.append("the V6 side lines do not cover frames L, R and bulk at q 0.105")
        ok = not bad and dec == 6300 and mis == 0 and sm == 0
        body = f"types=7 decodes={dec} seed=6102 mismatches={mis} side=L,R,bulk side_decodes={sd} side_mismatches={sm}"
    o16 = outs16(files, os.path.dirname(os.path.abspath(vsdir)))
    head = f"{gate} q=0.105 kit={kit8} " + ("eng=code_r2" if gate == "C-V5r2" else "geoms=8:11,16:23,24:35 eng=code_r2")
    finish(ok, ("PASS " if ok else "FAIL ") + f"{head} {body} outs={o16}" + ("" if ok else " (" + "; ".join(bad)[:200] + ")"))

if gate == "C-V3":
    VL, VN, run, sdir, ss = int(a[0]), int(a[1]), a[2], a[3], a[4]
    VR, kit8 = 3 * VL // 2 - 1, sha(used(ss))[:8]
    rx = re.compile(r"V3 S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) n=1: event mismatches (\d+), "
                    r"window-output mismatches (\d+) \(of (\d+)\), bad (\d+)")
    n = em = wm = wins = 0
    bad = [] if snap_named(run, ss) else ["RUN_C/SNAPSHOT.txt does not name this snapshot"]
    for pre, rm in (("v3a", VR), ("v3b", VL - 1)):
        for k in range(VN):
            p = used(os.path.join(run, "gC", "out", f"{pre}-{k}.out"))
            ms = [m for m in (rx.match(l) for l in open(p)) if m] if os.path.isfile(p) else []
            if len(ms) == 1 and ms[0].group(1, 2, 3, 4, 5) == (Q5, str(VL), str(VR), str(rm), str(VR + 1)):
                n += 1; em += int(ms[0][6]); wm += int(ms[0][7]); wins += int(ms[0][8])
            else:
                bad.append(f"{pre}-{k}")
    sl, _ = side_lines(sdir, "V3")
    sm = sum(int(g[9]) + int(g[10]) for g in sl)
    if not {"L", "R"} <= {g[5] for g in sl} or any(g[0:3] != (Q5, str(VL), str(VR)) for g in sl):
        bad.append("the V3 side lines do not cover frames L and R at this point")
    ok = not bad and n == 2 * VN and em == 0 and wm == 0 and sm == 0
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-V3 q=0.105 L={VL} R={VR} mband={VR + 1} eng=code_r2 kit={kit8} runs={n} "
           f"rm={VR},{VL - 1} seeds=3110-{3110 + VN - 1},3130-{3130 + VN - 1} event_mismatches={em} window_mismatches={wm} "
           f"windows={wins} side=L,R side_runs={len(sl)} side_mismatches={sm}" + ("" if ok else f" ({'; '.join(bad)[:160]})"))

if gate == "C-V4":
    VL, VN, run, sdir, ss = int(a[0]), int(a[1]), a[2], a[3], a[4]
    VR, kit8 = 3 * VL // 2 - 1, sha(used(ss))[:8]
    rx = re.compile(r"V4 S3' q=(\S+) L=(\d+) R=(\d+) Rm=(\d+) mband=(\d+) code 8x8 blocks, n=(\d+): block-event mismatches "
                    r"(\d+) of (\d+) \(bad \d+\); invalid full corrections (\d+) of (\d+)")
    n = bm = be = inv = found = 0
    bad = [] if snap_named(run, ss) else ["RUN_C/SNAPSHOT.txt does not name this snapshot"]
    for nm in ("v4-c0", "v4-c1"):
        p = used(os.path.join(run, "gC", "out", nm + ".out"))
        ms = [m for m in (rx.match(l) for l in open(p)) if m] if os.path.isfile(p) else []
        if len(ms) == 1 and ms[0].group(1, 2, 3, 4, 5, 6) == (Q5, str(VL), str(VR), str(VR), str(VR + 1), str(VN)):
            found += 1; n += int(ms[0][6]); bm += int(ms[0][7]); be += int(ms[0][8]); inv += int(ms[0][9])
    sl, _ = side_lines(sdir, "V4")
    ss_n, ss_m = sum(int(g[7]) for g in sl), sum(int(g[9]) + int(g[12]) for g in sl)
    if not sl or any(g[0:3] != (Q5, str(VL), str(VR)) for g in sl):
        bad.append("no V4 side line at this point")
    ok = not bad and found == 2 and bm == 0 and inv == 0 and ss_m == 0
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-V4 q=0.105 L={VL} R={VR} Rm={VR} mband={VR + 1} eng=code_r2 kit={kit8} "
           f"blocks=8x8 samples={n} seeds=4102,4104 block_event_mismatches={bm} block_events={be} invalid={inv} side=L,R "
           f"side_samples={ss_n} side_mismatches={ss_m}" + ("" if ok else f" ({'; '.join(bad)[:160]})"))


def s1_cmp(cmp_p, plan_p, L, R):
    """one geometry of the S1 identity gate (REDACTED_NAME/S/gate_s1_2a.py's compare output and plan): per set (draws,
    targets, mismatches), and whether K1 passed with every target present on both sides"""
    P = json.load(open(used(plan_p)))
    lines = [l.rstrip("\n") for l in open(used(cmp_p))] if os.path.isfile(cmp_p) else []
    ev.extend(lines[:12])
    per = {}
    for d in P.get("draws", []):
        per.setdefault(int(d["set"]), [0, 0, 0])[0] += 1
    hm = [m for m in (re.fullmatch(r"geo \d+ \(L (\d+), R (\d+)\): targets (\d+), joint present (\d+), single present (\d+); "
                                   r"mismatches (\d+)", l) for l in lines) if m]
    for m in (re.fullmatch(r"  set (\d+): targets (\d+), mismatches (\d+)", l) for l in lines):
        if m:
            per.setdefault(int(m[1]), [0, 0, 0])[1:] = [int(m[2]), int(m[3])]
    k1 = any(re.fullmatch(r"K1 geo \d+: PASS \(0 mismatches\)", l) for l in lines)
    ok = (len(hm) == 1 and hm[0].group(1, 2) == (str(L), str(R)) and hm[0][3] == hm[0][4] == hm[0][5] and k1
          and float(P.get("q", 0)) == float(Q5) and (int(P.get("L", 0)), int(P.get("R", 0))) == (L, R))
    return ok, per


if gate in ("C-S1-G1", "C-S1-G2", "C-S1-G3"):
    cdir, ss = a
    kit8 = sha(used(ss))[:8]
    sets = {"C-S1-G1": (0, 1), "C-S1-G2": (2, 3), "C-S1-G3": (4,)}[gate]
    want = {"C-S1-G1": 800, "C-S1-G2": 1120, "C-S1-G3": 400}[gate]
    bad = [] if snap_named(cdir, ss) else ["CMPDIR/SNAPSHOT.txt does not name this snapshot"]
    dr = cm = mm = 0
    for g, (L, R) in enumerate([(16, 23), (24, 35)]):
        ok_g, per = s1_cmp(os.path.join(cdir, f"cmp_g{g}.out"), os.path.join(cdir, f"plan_g{g}.json"), L, R)
        if not ok_g:
            bad.append(f"geo {g}: K1 not PASS with every target present, or another point")
        for s in sets:
            d, t, x = per.get(s, [0, 0, 0])
            dr += d; cm += t; mm += x
    files = [os.path.join(cdir, f) for f in ("cmp_g0.out", "cmp_g1.out", "plan_g0.json", "plan_g1.json")]
    o16 = outs16([f for f in files if os.path.isfile(f)], cdir)
    ok = not bad and dr == want and mm == 0 and cm > 0
    body = {"C-S1-G1": f"draws={dr} comparisons={cm}", "C-S1-G2": f"subsets=14x2 draws={dr}", "C-S1-G3": f"draws={dr}"}[gate]
    finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} q=0.105 kit={kit8} geoms=16:23,24:35 eng=code_r2 {body} mismatches={mm} "
           f"outs={o16}" + ("" if ok else f" ({'; '.join(bad)[:160]})"))

if gate == "C-S1-B1":
    L, bdir, ss = int(a[0]), a[1], a[2]
    R, kit8 = 3 * L // 2 - 1, sha(used(ss))[:8]
    bad = [] if snap_named(bdir, ss) else ["B1DIR/SNAPSHOT.txt does not name this snapshot"]
    ok_g, per = s1_cmp(os.path.join(bdir, "cmp_b1.out"), os.path.join(bdir, "plan_b1.json"), L, R)
    if not ok_g:
        bad.append("K1 not PASS with every target present, or another point")
    sd = per.get(0, [0])[0] + per.get(1, [0])[0]
    ud = per.get(2, [0])[0] + per.get(3, [0])[0]
    bd = per.get(4, [0])[0]
    mm = sum(v[2] for v in per.values())
    o16 = outs16([f for f in (os.path.join(bdir, "cmp_b1.out"), os.path.join(bdir, "plan_b1.json")) if os.path.isfile(f)], bdir)
    ok = not bad and sd == 40 and bd == 10 and ud >= 1 and mm == 0
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-S1-B1 q=0.105 L={L} R={R} eng=code_r2 kit={kit8} side_draws={sd} "
           f"subset_draws={ud} bulk_draws={bd} mismatches={mm} outs={o16}" + ("" if ok else f" ({'; '.join(bad)[:160]})"))


def recs(p):
    return [json.loads(l) for l in open(used(p)).read().split("\n")[:-1]] if os.path.isfile(p) else []


FULLT = {"L": ["L0", "L1", "L2", "bulk"], "R": ["R0", "R1", "R2", "bulk"], "bulk": ["bulk"]}

if gate.startswith("C-S1-B2@"):
    kind, L, rdir = gate.split("@", 1)[1], int(a[0]), a[1]
    R = 3 * L // 2 - 1
    if kind not in FULLT:
        fail("kind is bulk, L or R")
    jks = ["bulk-only"] if kind == "bulk" else ["full", "riderless", "union"]
    peak, tpw, bad = 0, 0.0, []
    for jk in jks:
        rs = recs(os.path.join(rdir, f"b2_{kind}-{jk}.jsonl" if kind != "bulk" else "b2_bulk-only.jsonl"))
        tg = FULLT[kind] if jk in ("full", "bulk-only") else (FULLT[kind][:3] if jk == "riderless" else None)
        good = len(rs) == 3 and all(r.get("q") == float(Q5) and r.get("L") == L and r.get("R") == R and r.get("frame") == kind
                                    and r.get("eng") == "code_r2" and not r.get("stalled") and "maxrss_mb" in r and "t_pw" in r
                                    and (r.get("targets") == tg if tg else r.get("targets") not in (FULLT[kind], FULLT[kind][:3])
                                         and set(r.get("targets") or ["x"]) <= set(FULLT[kind])) for r in rs)
        ev.append(f"{jk}: {len(rs)} records; maxrss_mb {[r.get('maxrss_mb') for r in rs]}; t_pw {[r.get('t_pw') for r in rs]}")
        if not good:
            bad.append(jk)
            continue
        peak = max(peak, max(int(r["maxrss_mb"]) for r in rs))
        tpw = max(tpw, sum(float(r["t_pw"]) for r in rs) / 3)
    if bad:
        fail(f"q=0.105 kind={kind} L={L} R={R}: job kinds without 3 good records of this point: {','.join(bad)}")
    finish(True, f"PASS C-S1-B2 q=0.105 kind={kind} L={L} R={R} eng=code_r2 K=3 samples=3 jobkinds={','.join(jks)} "
                 f"peak_rss_mb={peak} t_pw_s={tpw:.1f} memorymax={math.ceil(1.25 * peak / 1024)}")

if gate == "C-S1-K2":
    L, nw, rdir = int(a[0]), int(a[1]), a[2]
    R = 3 * L // 2 - 1
    mean = lambda rs: sum(float(r["t_pw"]) for r in rs) / len(rs)  # noqa: E731
    pt = lambda r: r.get("q") == float(Q5) and r.get("L") == L and r.get("R") == R and not r.get("stalled")  # noqa: E731
    single = {t: [r for r in recs(os.path.join(rdir, f"k2_{t}.jsonl")) if pt(r) and r.get("type") == t] for t in TYPES}
    frame = {s: [r for r in recs(os.path.join(rdir, f"k2_{s}_frame.jsonl")) if pt(r) and r.get("frame") == s
                 and r.get("targets") == FULLT[s]] for s in ("L", "R")}
    if any(not v for v in list(single.values()) + list(frame.values())):
        fail(f"q=0.105 L={L} R={R}: a type or side has no good record")
    ft = {s: mean(frame[s]) for s in frame}
    st = {s: sum(mean(single[t]) for t in FULLT[s]) for s in frame}
    rt = {s: ft[s] / st[s] for s in frame}
    l1 = max(int(r["maxrss_mb"]) for r in single["L1"])
    fp = max(int(r["maxrss_mb"]) for s in frame for r in frame[s])
    rep = "yes" if max(rt.values()) > 0.55 or fp > 1.20 * l1 else "no"
    ev.append(f"records: " + ", ".join(f"{k} {len(v)}" for k, v in list(single.items()) + list(frame.items())))
    ok = max(rt.values()) <= 0.75
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-S1-K2 q=0.105 L={L} R={R} eng=code_r2 K=3 slots={nw} frame_t_s={ft['L']:.1f},"
           f"{ft['R']:.1f} singles_t_s={st['L']:.1f},{st['R']:.1f} ratio={rt['L']:.3f},{rt['R']:.3f} bound=0.75 reprice={rep}")

if gate in ("C-G1", "C-G2"):
    L, run = int(a[0]), a[1]
    R = 3 * L // 2 - 1
    p = used(os.path.join(run, "drvgate", "DRV_GATE.txt"))
    ls = [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    ev.extend(ls)
    m = re.fullmatch(rf"drv gate q=0\.105 L={L} R={R} engine code_r2 kind frames: equivalence (\d+)/(\d+), resume (\d+)/2, "
                     r".*: (PASS|FAIL)", ls[-1] if ls else "")
    if gate == "C-G1":
        ok = bool(m) and m[4] == "PASS" and m[1] == m[2] and int(m[1]) > 0
        body = f"equivalence={m[1]}/{m[2]}" if m else "equivalence=none"
    else:
        ok = bool(m) and m[4] == "PASS" and m[3] == "2"
        body = f"resume={m[3]}/2" if m else "resume=none"
    finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} q=0.105 L={L} R={R} Rm={R} mband={R + 1} eng=code_r2 kind=frames {body}")

if gate == "C-G3":
    SL, SC, SN, run = int(a[0]), int(a[1]), int(a[2]), a[3]
    SR = 3 * SL // 2 - 1
    p = used(os.path.join(run, "stallgate", "STALL_GATE.txt"))
    ls = [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    ev.extend(ls)
    m = re.fullmatch(rf"stall gate V4 q=0\.102 L={SL} R={SR} seed 9412404 cap {SC}s: code_r2 \d+/{SN} done, nd_kw_c \d+/{SN} "
                     r"done; .*code_r2 allowed: (yes|no)", ls[-1] if ls else "")
    ok = bool(m) and m[1] == "yes"
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-G3 q=0.102 L={SL} R={SR} Rm={SR} mband={SR + 1} seed=9412404 cap={SC} n={SN} "
           f"code_r2_allowed={m[1] if m else 'none'}")

if gate == "C-G8":
    g8, ss = a
    kit8 = sha(used(ss))[:8]
    rows = [l.rstrip("\n").split("\t") for l in open(used(os.path.join(g8, "g8_summary.tsv"))) if l.strip()]
    hdr = [r for r in rows if r[0] == "#snapshot"]
    tab = {r[0]: dict(x.split("=", 1) for x in r[1:]) for r in rows if not r[0].startswith("#")}
    ev.extend("\t".join(r) for r in rows)
    want = {"ok": dict(exits="0 0 0 0", lines="4", stall="0", kf_rows="0", kf_files="0"),
            "F1": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F2": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F2b": dict(exits="5 5 5 5", lines="0", stall="0", kf_rows="1", kf_files="1"),
            "F3": dict(exits="0 0 0 0", stall="3", kf_rows="0", kf_files="0", stall_limit="yes")}
    good = [c for c, w in want.items() if c in tab and all(tab[c].get(k) == v for k, v in w.items())]
    k = tab.get("kill", {})
    if (int(k.get("sample_wd", 0)) >= 1 and int(k.get("rerun_wd", 0)) >= 1 and int(k.get("job_wd", 0)) >= 1
            and k.get("stall") == k.get("stall_want") and k.get("kf_rows") == "0" and k.get("units_left") == "0"):
        good.append("kill")
    hdr_ok = bool(hdr) and len(hdr[0]) > 1 and hdr[0][1] == f"sha256={sha(ss)}"
    ok = len(good) == 6 and hdr_ok
    finish(ok, ("PASS " if ok else "FAIL ") + f"C-G8 kit={kit8} g8=kit_fault_stop steps=6 ok={len(good)}"
           + ("" if hdr_ok else " (the summary names another snapshot)"))

# ---- part 3: rows 5, 8 and 9 at the registered point (REDACTED_NAME's final forms of 2026-11-27, from REDACTED_NAME's: pin= after
# eng=code_r2; row 8 with both boxes' hashes; kit/gs105/keq_v1f_v6_c105.sh's layout RUN/out/)
def pnt5(L):
    R = 3 * int(L) // 2 - 1
    return 0.105, int(L), R, R, R + 1


def out_recs(run, name):
    p = used(os.path.join(run, "out", name + ".jsonl"))
    return [json.loads(l) for l in open(p) if l.strip()] if os.path.isfile(p) else []


def rec_hash16(rows):
    canon = [json.dumps({k: v for k, v in r.items() if k not in ("t_pw", "maxrss_mb")}, sort_keys=True) for r in rows]
    return hashlib.sha256(("\n".join(canon) + "\n").encode()).hexdigest()[:16], len(canon)


def v1_hash16(run, prefix):
    lines = []
    for j in range(7):
        p = used(os.path.join(run, "out", f"{prefix}-{j}.v1"))
        lines += [l.rstrip("\n") for l in open(p) if l.strip()] if os.path.isfile(p) else []
    lines.sort(key=lambda l: (l.split()[0], int(l.split()[1])))
    return hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()[:16], len(lines)


def pin_in_snap(pin_sums, snap_sums, runs):
    """pin= : the final pin's manifest; every one of its files must be in the snapshot at its sha256, and every run folder's
    SNAPSHOT.txt must name that snapshot"""
    def rows(p):
        out = set()
        for l in open(used(p)):
            if l.strip():
                h, q = l.split(None, 1)
                q = q.strip()
                out.add((h, q[2:] if q.startswith("./") else q))
        return out
    pr, sr = rows(pin_sums), rows(snap_sums)
    miss = sorted(q for h, q in pr - sr)
    bad = [r for r in runs if not snap_named(r, snap_sums)]
    ev.append(f"pin {sha(pin_sums)[:8]}: {len(pr)} files, {len(miss)} not in the snapshot {sha(snap_sums)[:8]}; runs naming another snapshot: {bad}")
    return sha(pin_sums)[:8], (not miss and not bad and len(pr) > 0), miss[:3] + bad[:2]


if gate.startswith(("C-KEQ@", "C-V1F@", "C-V6@")):
    base5, gl5 = gate.split("@", 1)
    L5 = int(a[0])
    if gl5 != str(L5):
        print(f"gate {gate} called with L {L5}: the name must carry the point"); sys.exit(2)
    P5 = pnt5(L5)
    pins_, snaps_ = a[-2], a[-1]
    runs5 = {"C-KEQ": [(a[2], "A"), (a[3], "B")], "C-V1F": [(a[1], "A"), (a[2], "B")], "C-V6": [(a[1], "A")]}[base5]
    pin8, pin_ok, pin_bad = pin_in_snap(pins_, snaps_, [r for r, _ in runs5])
    pt5 = f"q=0.105 L={P5[1]} R={P5[2]} Rm={P5[3]} mband={P5[4]} eng=code_r2 pin={pin8}"
    why5 = "" if pin_ok else f" (the pin is not in the snapshot or a run names another snapshot: {pin_bad})"
    if base5 == "C-KEQ":
        S05 = int(a[1])
        bad5, hs5 = [], {}
        for run, role in runs5:
            k3all, k1all = [], []
            for i, t in enumerate(TYPES):
                for nm in ("cd3", "cd1"):
                    rs = out_recs(run, f"{nm}-{t}")
                    good = len(rs) == 3 and all(r.get("q") == P5[0] and r.get("L") == P5[1] and r.get("R") == P5[2]
                                                and r.get("Rm") == P5[3] and r.get("mband") == P5[4] and r.get("eng") == "code_r2"
                                                and r.get("type") == t and r.get("seed") == S05 + 1000 * i and r.get("s") == s
                                                and "stalled" not in r for s, r in enumerate(rs))
                    if not good:
                        bad5.append(f"{role} {nm}-{t}: {len(rs)} records, not 3 in the design")
                    (k3all if nm == "cd3" else k1all).extend(rs)
            hs5[role] = (rec_hash16(k3all), rec_hash16(k1all))
            ev.append(f"box {role} ({run}): K 3 hash {hs5[role][0][0]} lines {hs5[role][0][1]}; K 1 hash {hs5[role][1][0]} lines {hs5[role][1][1]}")
        h5 = {hs5[r][i][0] for r in hs5 for i in (0, 1)}
        n5 = {hs5[r][i][1] for r in hs5 for i in (0, 1)}
        ok = pin_ok and not bad5 and len(h5) == 1 and n5 == {21}
        finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} {pt5} K=3,1 lines={min(n5)} boxes=2 hash={hs5['A'][0][0]} "
               f"single={hs5['A'][1][0]}" + ("" if ok else why5 + (f" (hashes {sorted(h5)}; " + "; ".join(bad5)[:150] + ")" if (bad5 or len(h5) > 1) else "")))
    if base5 == "C-V1F":
        t5 = {r: v1_hash16(run, "v1-tree") for run, r in runs5}
        b5 = v1_hash16(runs5[0][0], "v1-btree")
        ev.extend([f"V1-final tree box {r}: {h} lines {n}" for r, (h, n) in t5.items()] +
                  [f"V1-final base tree (box A; information, not required: A4's path need not match k8f): {b5[0]} lines {b5[1]}"])
        ok = pin_ok and t5["A"][0] == t5["B"][0] and t5["A"][1] == t5["B"][1] == 21
        finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} {pt5} lines={t5['A'][1]} boxes=2 boxA={t5['A'][0]} boxB={t5['B'][0]} "
               f"base={b5[0] if b5[1] == 21 else 'none'}" + ("" if ok else why5))
    if base5 == "C-V6":
        run5 = runs5[0][0]
        head5 = f"V6 q=0.105 L={P5[1]} R={P5[2]} Rm={P5[3]} mband={P5[4]} "
        rx5 = re.compile(r"output mismatches (\d+), weight mismatches (\d+), flag/nres mismatches (\d+)")
        n6 = mis6 = 0
        for t in TYPES:
            for k in range(3):
                p = used(os.path.join(run5, "out", f"v6-{t}-{k}.out"))
                last = [l for l in open(p) if l.startswith("V6 q=")][-1:] if os.path.isfile(p) else []
                m = rx5.search(last[0]) if last else None
                if last and last[0].startswith(head5) and f"types=['{t}']" in last[0] and m:
                    n6 += 1; mis6 += sum(int(x) for x in m.groups())
                    ev.append(f"v6-{t}-{k}: {last[0].strip()[:160]}")
                else:
                    ev.append(f"v6-{t}-{k}: no V6 line for this point and type")
        ok = pin_ok and n6 == 21 and mis6 == 0
        finish(ok, ("PASS " if ok else "FAIL ") + f"{gate} {pt5} samples={n6} mismatches={mis6}" + ("" if ok else why5))

print(f"unknown gate {gate}")
sys.exit(2)
