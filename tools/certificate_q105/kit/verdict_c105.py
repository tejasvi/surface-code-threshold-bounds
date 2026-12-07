"""Verdict lines of the q = .105 certificate's launch gates owned by REDACTED_NAME's desk (REDACTED_NAME's REG_q105 Sec. 8, TEMPLATE v4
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
    need = [p for p in km if re.search(r"/(kittest_c105\.sh|looktest_c105\.py|c105_q/(make_c105_jobs|assign_c105|look_c105|"
                                       r"merge_c105|an_cert_c105)\.py)$", p)]
    if len(need) != 7:
        fail(f"the kit manifest lists {len(need)} of the 7 C-KITTEST programs")
    bad = [p for p in files if p in km and km[p] != files[p]] + [p for p in need if p not in files]
    ev.extend(f"file {files.get(p, 'not run')[:16]} {p} (manifest {km.get(p, 'unlisted')[:16]})" for p in sorted(set(files) | set(need)))
    if bad:
        fail("files not at the kit manifest's sha256 or not run: " + " ".join(os.path.basename(p) for p in bad[:5]))
    steps = [l.split("\t") for l in rows if "\t" in l]
    want = ["frames", "queue", "flow", "merge", "an_cert", "looks", "gen", "keeper"]
    st = {s[0]: s for s in steps}
    if [s[0] for s in steps] != want or any(s[1:] != ["0", "ok"] for s in steps) or rows[-1] != f"KITTEST {len(want)}/{len(want)} ok":
        fail("steps: " + " ".join(f"{s[0]}:{'/'.join(s[1:])}" for s in steps))
    finish(True, f"PASS C-KITTEST kit={kit8} steps={len(want)} ok={len(want)} multi_target=ok curtailed=ok sealed=ok")

if gate == "C-LOOKTEST":
    summ, design, dec, ss, kman = a
    km = manifest(kman)
    kit8 = sha(used(ss))[:8]
    look = [h for p, h in km.items() if p.endswith("/c105_q/look_c105.py")]
    make = [h for p, h in km.items() if p.endswith("/c105_q/make_c105_jobs.py")]
    if len(look) != 1 or len(make) != 1:
        fail("the kit manifest does not list look_c105.py and make_c105_jobs.py once each")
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
    if [s[0] for s in sc] != list("ABCDEF") or any(s[1] != "ok" for s in sc):
        fail("scenarios: " + " ".join(f"{s[0]}:{s[1]}" for s in sc))
    cs = lambda v: ",".join(str(x) for x in v)  # noqa: E731
    finish(True, f"PASS C-LOOKTEST kit={kit8} look={look[0][:8]} L={z['L']} levels={z['levels']} n={z['n_bulk']},{z['n_edge']} "
                 f"c_bulk={cs(z['c_b'])} c_edge={cs(z['c_e'])} scenarios=6 ok=6")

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

fail(f"unknown gate {gate}")
