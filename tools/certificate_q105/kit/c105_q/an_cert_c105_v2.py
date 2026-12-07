"""an_cert_c105_v2.py = an_cert_c105.py (REDACTED_SHA, its REG_EPS fill kept byte for byte) with the bulk in dealing order (REDACTED_NAME's
RULING_q105_rehome_bulkorder_REDACTED_NAME_v1 REDACTED_SHA, m5 rule (b); REDACTED_NAME desk, written by successor REDACTED_NAME): --queue QUEUE_DIR in
place of --dealt, the bulk-carrying chunks ordered by their lines in the append-only dealing ledger QUEUE_DIR/assigned.txt
("<job index> <box>"), --kit-log only with --go-halt (no logged decision may predate the launch), and REDACTED_NAME's count check
on every logged decision (its "count k of n" against this analysis' recount; see --kit-log). Checked before any
record is read: every ledger line "<job index> <box>" with a registered list index (job index = the line's position in
the registered list), no index twice; the master job files QUEUE_DIR/box<B>.jobs each hold exactly box B's ledger jobs in
ledger order (so every dealt line is in the ledger once and the order per box agrees); else a verification failure. The
sha256 of the ledger and of each master job file are printed (the END record and the analysis inputs carry them).
Registered analysis of the q = .105 certificate with S1 side frames, sequential form, seven types (REDACTED_NAME; q = .104's
an_cert_c104.py with per-type extraction from multi-target frame records, the bulk order of S1 item 2 rebuilt from the
dealt lines and the chunk files, and the REG_q105 constants). Standalone: it imports nothing from the kit, never reads the
kit's look state, and reads the kit's decision log only with --kit-log, to check it against its own decisions.
Design (the FINAL JSON): q, L, R, Rm, mband, types, chunk, frames {bulk, L, R: number of chunks}, file_prefix, n_max and
looks per type, eps_star per type, alpha_type, alpha_look, seed_base, seed_step_type, test_thresholds. The REG's
constants are held here too (REG_EPS: FILL at the freeze from REG_q105 Sec. 1; a design without "test_thresholds": true
that differs from them is a verification failure).
Self-check of each type's looks (before any record is read), as q = .104: n_j = chunks_j x chunk, increasing, the last
look = n_max; c_j = kmax(n_j, eps*_t, alpha_look); the type's union sum_j BinomCDF(c_j; n_j, eps*_t) <= alpha_type.
Registered list: every chunk of the three frame kinds in increasing c / N_k (exact fractions), ties bulk, L, R (REG
Sec. 6). The dealt lines (the keeper's master job files QUEUE_DIR/box<B>.jobs; each a registered line whose targets field
is an ordered, non-empty subset of its kind's full list) give each dealt chunk's targets.
Registered order per type (REG S1 item 2):
- an edge type of side S: the dealt chunks of kind S whose targets hold it, in chunk order; they must be chunks 0, 1, ...
  without a gap (a type is dealt from the start until it is decided);
- bulk: the dealt chunks of any kind whose targets hold bulk, in ledger order (QUEUE_DIR/assigned.txt).
Per type, along its order, the complete registered-order prefix (the longest run of complete chunks):
- a chunk file RESDIR/<prefix>_<kind>_c<chunk:05d>.jsonl must be listed in --sums with its sha256; it is complete when it
  holds exactly `chunk` newline-terminated lines and nothing after the last; fewer end the prefix; more fail;
- every line is verified: frame = its kind, targets = its dealt targets, seed = seed_base + seed_step_type x i_k + chunk
  (i_k = 0, 1, 2 for bulk, L, R), s = 0 .. chunk - 1 in file order, q, L, R (Rm, mband where present) equal to the
  design's; a normal record carries per_target entries in target order, each with boolean flag and long; a stall line
  carries "stalled": true and per_target entries all flag true; (seed, s) never repeats over different chunks;
- bad for type t iff its entry has flag or long true (a stall line is bad for every target);
- look j is reached when the prefix holds the type's first chunks_j chunks; k_j = the bad count over them; accept at the
  first look with k_j <= c_j (chunks beyond the accepting look are never read); futility at the first prefix length whose
  count exceeds c_3.
--kit-log DECISIONS.log: lines "<utc> <type> <j> accept|continue|fail count <k> of <n> (complete|curtailed)" (the look
program's form). Every logged decision must be one this analysis makes on complete prefixes: continue iff c_j < k_j <= c_3
at a reached look; accept at this analysis' accepting look; fail iff a reached look's k_j > c_3 or the type's futility point
lies within that look's prefix. REDACTED_NAME's count check: n is look j's n_j; a complete decision's k equals the recount k_j on
the full look-j prefix; a curtailed one has c < k <= k_j (c = c_j for continue, c_3 for fail; the ledger is append-only,
so the chunks the keeper counted keep their places inside the final look-j prefix), or, for a fail whose look-j prefix is
not complete here (the fleet stopped), c_3 < k <= the count over the complete chunks of that prefix here (a larger k means
records the keeper counted are missing) with this analysis' own futility within look j.
S2-lite (a) posts continue and fail before a prefix completes; counts only grow, so the complete prefix must agree.
--go-halt GOHALT_LOG (required with --kit-log; c105_go_halt_v5.sh's log ops/halt_metadata_<REGN>_<time>.txt, first line
"# go_halt <REGN> launch <UTC> halt_h <H> halt_epoch <E>"): every logged decision's UTC must be at or after that launch
(a stale or foreign decision log is a kit-log mismatch).
Exit codes: 0 accepted; 4 not accepted (a type failed); 3 verification failure; 5 kit-log mismatch; 6 incomplete.
usage: an_cert_c105_v2.py FINAL.json RESDIR --queue QUEUE_DIR [--sums SUMS] [--kit-log DECISIONS.log --go-halt GOHALT_LOG]"""
import sys, os, json, math, glob, hashlib, re
from fractions import Fraction
from scipy.stats import binom
from scipy.optimize import brentq

REG_TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
REG_EPS = {"bulk": 3.62e-4, "L0": 1.7376e-3, "L1": 1.7376e-3, "L2": 1.7376e-3, "R0": 1.7376e-3, "R1": 1.7376e-3, "R2": 1.7376e-3}  # filled 2026-11-28 by REDACTED_NAME (REDACTED_NAME's word, option a): REG_q105 Sec. 1, M3c 3.62e-4 and 4.8 x 3.62e-4
REG_A_TYPE, REG_A_LOOK, REG_STEP = 1e-9, 1e-9 / 3, 1_000_000
KINDS = ["bulk", "L", "R"]
FULL = {"bulk": ["bulk"], "L": ["L0", "L1", "L2", "bulk"], "R": ["R0", "R1", "R2", "bulk"]}
SIDE_OF = {"L0": "L", "L1": "L", "L2": "L", "R0": "R", "R1": "R", "R2": "R"}


def cp_upper(k, n, alpha):
    if k >= n:
        return 1.0
    la = math.log(alpha)
    f = lambda p: binom.logcdf(k, n, p) - la  # noqa: E731
    lo, hi = 1e-300, 1.0 - 1e-16
    if f(lo) < 0:
        return 0.0
    return brentq(f, lo, hi, xtol=1e-18, rtol=1e-14, maxiter=500)


def kmax(n, eps, alpha):
    la, k = math.log(alpha), -1
    while k + 1 <= n and binom.logcdf(k + 1, n, eps) <= la:
        k += 1
    return k


class VerifyError(Exception):
    pass


def main():
    args = sys.argv[1:]
    opt = {}
    for o in ("--kit-log", "--sums", "--queue", "--go-halt"):
        if o in args:
            i = args.index(o)
            opt[o] = args[i + 1]
            del args[i:i + 2]
    if len(args) != 2 or "--queue" not in opt or ("--kit-log" in opt) != ("--go-halt" in opt):
        print(__doc__.strip().splitlines()[-1]); sys.exit(2)
    dpath, resdir = args
    d = json.load(open(dpath))
    q, L, R, Rm, mband = float(d["q"]), int(d["L"]), int(d["R"]), d.get("Rm"), d.get("mband")
    types, ch, pre = list(d["types"]), int(d["chunk"]), d["file_prefix"]
    NK = {k: int(d["frames"][k]) for k in KINDS}
    n_max = {t: int(d["n_max"][t]) for t in types}
    looks = {t: sorted(d["looks"][t], key=lambda x: int(x["j"])) for t in types}
    eps = {t: float(d["eps_star"][t]) for t in types}
    a_type, a_look = float(d["alpha_type"]), float(d["alpha_look"])
    sbase, sstep = int(d["seed_base"]), int(d["seed_step_type"])
    test_thr = d.get("test_thresholds") is True
    print(f"an_cert_c105: design {d.get('name', '?')}, q {q}, L {L}, R {R}; types {' '.join(types)}; chunk {ch}; frames "
          + ", ".join(f"{k} {NK[k]}" for k in KINDS) + f"; alpha_type {a_type:g}, alpha_look {a_look:.6g}; results {resdir}")
    bad = []
    if not test_thr:
        if types != REG_TYPES or REG_EPS is None or any(eps[t] != REG_EPS[t] for t in types) or a_type != REG_A_TYPE \
                or a_look != REG_A_LOOK or sstep != REG_STEP:
            bad.append("types, eps_star, alpha or the seed step differ from the REG's (or REG_EPS is not filled)")
    for t in types:
        prev, union = 0, 0.0
        print(f"type {t}: n_max {n_max[t]:,}, eps* {eps[t]:g}")
        if [int(x["j"]) for x in looks[t]] != [1, 2, 3]:
            bad.append(f"{t}: looks are not j = 1, 2, 3")
        for x in looks[t]:
            j, n_j, m_j, c_j = int(x["j"]), int(x["n"]), int(x["chunks"]), int(x["c"])
            if n_j != m_j * ch or m_j <= prev:
                bad.append(f"{t} look {j}: n {n_j}, chunks {m_j}")
            prev = m_j
            cdf = float(binom.cdf(c_j, n_j, eps[t]))
            union += cdf
            km = kmax(n_j, eps[t], a_look)
            u = cp_upper(c_j, n_j, a_look) if c_j >= 0 else float("nan")
            print(f"  look {j}: n_j {n_j:,} ({m_j:,} chunks), c_j {c_j}, kmax {km}, BinomCDF(c_j; n_j, eps*) {cdf:.4g}, "
                  f"CP(c_j) {u:.7g}, margin {eps[t] - u:.3g}")
            if km != c_j and not test_thr:
                bad.append(f"{t} look {j}: c_j {c_j} != kmax {km}")
        if int(looks[t][-1]["n"]) != n_max[t]:
            bad.append(f"{t}: last look != n_max")
        print(f"  union {union:.4g} (<= alpha_type {a_type:g}: {'yes' if union <= a_type else 'NO'})"
              + ("  [TEST thresholds: information only]" if test_thr else ""))
        if union > a_type and not test_thr:
            bad.append(f"{t}: union {union:.4g} > alpha_type")
    if bad:
        print("VERIFICATION FAILURE (design self-check): " + "; ".join(bad)); sys.exit(3)
    c = {t: [int(x["c"]) for x in looks[t]] for t in types}
    mj = {t: [int(x["chunks"]) for x in looks[t]] for t in types}
    sums = None
    if "--sums" in opt:
        sums = {}
        for line in open(opt["--sums"]):
            if line.strip():
                h, n = line.rstrip("\n").split(None, 1)
                sums[n.strip().lstrip("*")] = h
    try:
        # registered list and dealt targets
        order_list = sorted((Fraction(cc, NK[k]), i, cc) for i, k in enumerate(KINDS) for cc in range(NK[k]))
        lidx = {(KINDS[i], cc): n for n, (_, i, cc) in enumerate(order_list)}
        # the dealing ledger and the master job files (REDACTED_NAME's rule (b))
        qd = opt["--queue"]
        led = os.path.join(qd, "assigned.txt")
        if not os.path.isfile(led):
            raise VerifyError("no dealing ledger QUEUE_DIR/assigned.txt")
        byidx = {n: kc for kc, n in lidx.items()}
        ledger, ledbox = [], {}
        for line in open(led):
            f = line.split()
            if len(f) != 2 or not f[0].isdigit() or not f[1].isdigit():
                raise VerifyError(f"ledger line malformed: {line.strip()[:80]}")
            if int(f[0]) not in byidx:
                raise VerifyError(f"ledger job index {f[0]} is not a registered list index")
            ledger.append(byidx[int(f[0])])
            ledbox.setdefault(f[1], []).append(byidx[int(f[0])])
        if len(set(ledger)) != len(ledger):
            raise VerifyError("a job index appears twice in the ledger")
        lpos = {kc: n for n, kc in enumerate(ledger)}
        dealt, boxf, jsha = {}, {}, []
        for p in sorted(glob.glob(os.path.join(qd, "box*.jobs"))):
            m = re.fullmatch(r"box(\d+)\.jobs", os.path.basename(p))
            if not m:
                raise VerifyError(f"master job file name {os.path.basename(p)}")
            jsha.append(f"{os.path.basename(p)} {hashlib.sha256(open(p, 'rb').read()).hexdigest()}")
            for line in open(p):
                f = line.split()
                if not f:
                    continue
                if len(f) != 18 or f[3] != "s1drv/s1drv.py" or f[11] not in KINDS:
                    raise VerifyError(f"dealt line malformed: {line.strip()[:120]}")
                k, cc = f[11], int(f[2].rsplit("_c", 1)[1][:-6])
                tg = f[12].split(",")
                if (k, cc) not in lidx or not tg or tg != [x for x in FULL[k] if x in tg] or len(set(tg)) != len(tg):
                    raise VerifyError(f"dealt line not a registered chunk with a target subset: {line.strip()[:120]}")
                if f[2] != f"res_c105/{pre}_{k}_c{cc:05d}.jsonl" or int(f[14]) != sbase + sstep * KINDS.index(k) + cc:
                    raise VerifyError(f"dealt line file or seed: {line.strip()[:120]}")
                if (k, cc) in dealt:
                    raise VerifyError(f"chunk {k} {cc} dealt twice")
                dealt[(k, cc)] = tg
                boxf.setdefault(m[1], []).append((k, cc))
        if boxf != ledbox:
            raise VerifyError("the ledger and the master job files disagree (a box, a job or the order within a box)")
        print(f"ledger {led} sha256 {hashlib.sha256(open(led, 'rb').read()).hexdigest()} ({len(ledger)} jobs); "
              f"master job files: {'; '.join(jsha)}")
        orders = {}
        for t in types:
            if t == "bulk":
                orders[t] = sorted((kc for kc, tg in dealt.items() if "bulk" in tg), key=lambda kc: lpos[kc])
            else:
                s = SIDE_OF[t]
                cs = sorted(cc for (k, cc), tg in dealt.items() if k == s and t in tg)
                if cs != list(range(len(cs))):
                    raise VerifyError(f"{t}: its side's dealt chunks are not 0, 1, ... without a gap")
                orders[t] = [(s, cc) for cc in cs]
        cache, seen = {}, {}

        def chunk_bad(kc):
            """per-target bad counts of a complete chunk, or None if incomplete (verified, cached)"""
            if kc in cache:
                return cache[kc]
            k, cc = kc
            name = f"{pre}_{k}_c{cc:05d}.jsonl"
            p = os.path.join(resdir, name)
            if not os.path.exists(p):
                cache[kc] = None
                return None
            if sums is not None and name not in sums:
                raise VerifyError(f"{name} is not listed in the SUMS file")
            b = open(p, "rb").read()
            if sums is not None:
                import hashlib
                if hashlib.sha256(b).hexdigest() != sums[name]:
                    raise VerifyError(f"{name} differs from its SUMS entry")
            if b and not b.endswith(b"\n"):
                cache[kc] = None
                return None
            lines = b.split(b"\n")[:-1]
            if len(lines) < ch:
                cache[kc] = None
                return None
            if len(lines) > ch:
                raise VerifyError(f"{name}: {len(lines)} lines > chunk {ch}")
            tg = dealt[kc]
            seed = sbase + sstep * KINDS.index(k) + cc
            if seed in seen and seen[seed] != kc:
                raise VerifyError(f"seed {seed} repeats over chunks")
            seen[seed] = kc
            cnt = {t: 0 for t in tg}
            for s, line in enumerate(lines):
                r = json.loads(line)
                if r.get("frame") != k or r.get("targets") != tg or r.get("seed") != seed or r.get("s") != s or \
                        r.get("q") != q or r.get("L") != L or r.get("R") != R:
                    raise VerifyError(f"{name} line {s + 1}: frame, targets, seed, s, q, L or R")
                if "Rm" in r and Rm is not None and r["Rm"] != Rm or "mband" in r and mband is not None and r["mband"] != mband:
                    raise VerifyError(f"{name} line {s + 1}: Rm or mband")
                pt = r.get("per_target")
                if not isinstance(pt, list) or [e.get("type") for e in pt] != tg:
                    raise VerifyError(f"{name} line {s + 1}: per_target types")
                if r.get("stalled") is True:
                    if not all(e.get("flag") is True for e in pt):
                        raise VerifyError(f"{name} line {s + 1}: a stall line with a target not flagged")
                    for t in tg:
                        cnt[t] += 1
                    continue
                for e in pt:
                    if not isinstance(e.get("flag"), bool) or not isinstance(e.get("long"), bool):
                        raise VerifyError(f"{name} line {s + 1}: flag / long not boolean")
                    cnt[e["type"]] += int(e["flag"] or e["long"])
            cache[kc] = cnt
            return cnt

        res, parts = {}, {}
        for t in types:
            cum, verdict, rows = [0], None, []
            for kc in orders[t]:
                cb = chunk_bad(kc)
                if cb is None:
                    break
                cum.append(cum[-1] + cb[t])
                P = len(cum) - 1
                if cum[-1] > c[t][2] and verdict is None:
                    verdict = ("FAIL", P)
                for j in range(3):
                    if P == mj[t][j]:
                        n_j = mj[t][j] * ch
                        rows.append((j + 1, n_j, cum[P], c[t][j]))
                        print(f"  {t} look {j + 1}: n_j {n_j:,} k_j {cum[P]} c_j {c[t][j]} CP {cp_upper(cum[P], n_j, a_look):.7g}")
                        if verdict is None and cum[P] <= c[t][j]:
                            verdict = ("ACCEPT", j + 1)
                if verdict and verdict[0] == "ACCEPT":
                    break
            res[t] = (verdict, rows, len(cum) - 1)
            if not (verdict and verdict[0] == "ACCEPT"):           # REDACTED_NAME: a curtailed fail's look-j prefix may be incomplete
                parts[t] = {j + 1: sum(cb[t] for cb in (chunk_bad(kc) for kc in orders[t][:mj[t][j]]) if cb is not None)
                            for j in range(3)}
            print(f"VERDICT {t} " + (f"{verdict[0]} {verdict[1]}" if verdict else f"UNDECIDED {len(cum) - 1}"))
    except VerifyError as e:
        print("VERIFICATION FAILURE: " + str(e)); sys.exit(3)
    if "--kit-log" in opt:
        errs = []
        gl = open(opt["--go-halt"]).readline()
        gm = re.fullmatch(r"# go_halt (\S+) launch (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ) halt_h (\d+) halt_epoch (\d+)\n?", gl)
        if not gm:
            print("KIT LOG MISMATCH: the go-halt log's first line is not '# go_halt REGN launch UTC halt_h H halt_epoch E'"); sys.exit(5)
        launch = gm[2]
        print(f"go-halt log: {gm[1]} launch {launch}")
        for ln, line in enumerate(open(opt["--kit-log"]), 1):
            f = line.split()
            if len(f) < 9 or not re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", f[0]) or f[1] not in res or \
                    not f[2].isdigit() or not 1 <= int(f[2]) <= 3 or f[3] not in ("accept", "continue", "fail") or \
                    f[4] != "count" or not f[5].isdigit() or f[6] != "of" or not f[7].isdigit() or \
                    f[8] not in ("(complete)", "(curtailed)"):
                errs.append(f"kit log line {ln} malformed"); continue
            if f[0] < launch:
                errs.append(f"kit log line {ln} ({f[0]}) predates the launch {launch}"); continue
            t, j, dec = f[1], int(f[2]), f[3]
            verdict, rows, P = res[t]
            row = [r for r in rows if r[0] == j]
            if dec == "accept" and verdict != ("ACCEPT", j):
                errs.append(f"{t} accept at look {j} not reproduced")
            elif dec == "continue" and not (row and c[t][j - 1] < row[0][2] <= c[t][2]):
                errs.append(f"{t} continue at look {j} not reproduced")
            elif dec == "fail" and not ((row and row[0][2] > c[t][2]) or (verdict and verdict[0] == "FAIL" and verdict[1] <= mj[t][j - 1])):
                errs.append(f"{t} fail at look {j} not reproduced")
            kk, nn, how = int(f[5]), int(f[7]), f[8][1:-1]           # REDACTED_NAME's count check
            kj = row[0][2] if row else None
            if nn != mj[t][j - 1] * ch:
                errs.append(f"{t} look {j}: kit n {nn} is not the look's n {mj[t][j - 1] * ch}")
            elif how == "complete":
                if kk != kj:
                    errs.append(f"{t} look {j}: complete kit count {kk} != recount {kj}")
            elif dec == "accept":
                errs.append(f"{t} look {j}: a curtailed accept")
            else:
                th = c[t][2] if dec == "fail" else c[t][j - 1]
                if kk <= th:
                    errs.append(f"{t} look {j}: curtailed kit count {kk} not above {th}")
                elif kj is not None and kk > kj:
                    errs.append(f"{t} look {j}: curtailed kit count {kk} > recount {kj}")
                elif kj is None and not (dec == "fail" and verdict and verdict[0] == "FAIL" and verdict[1] <= mj[t][j - 1]
                                         and kk <= parts.get(t, {}).get(j, -1)):
                    errs.append(f"{t} look {j}: curtailed kit count {kk} without a complete look-{j} prefix here "
                                f"(completed part {parts.get(t, {}).get(j)})")
        if errs:
            print("KIT LOG MISMATCH: " + "; ".join(errs)); sys.exit(5)
        print("kit log: every decision reproduced")
    if all(res[t][0] and res[t][0][0] == "ACCEPT" for t in types):
        print("CERTIFICATE ACCEPTED: all 7 types accepted at some look (intersection-union test, alpha_type per type)")
        sys.exit(0)
    if any(res[t][0] and res[t][0][0] == "FAIL" for t in types):
        print("CERTIFICATE NOT ACCEPTED: a type failed (futility)"); sys.exit(4)
    print("INCOMPLETE: some type is undecided"); sys.exit(6)


if __name__ == "__main__":
    main()
