"""Registered analysis of the q = .104 certificate, sequential form, seven types (REG_q104 Sec. 4 and 7; REDACTED_NAME B4.144
A1): REDACTED_NAME's q = .103 analysis an_cert_c103.py (code_c103, REDACTED_SHA) with one row of looks per type (the bulk row for
bulk, the edge row for each edge type), eps*_t per type, 5-digit chunk numbers, the certificate's file names and the
merge's SUMS list.  Standalone: it imports nothing from the kit, never reads the kit's look state, and reads the kit's
decision log only with --kit-log, to check it against its own decisions.

Design: the kit's FINAL JSON (q, L, R, Rm, mband, types, chunk, n_max and looks per type, seed_base, seed_step_type,
eps_star per type, alpha_type, alpha_look, test_thresholds).  The REG's constants are held here too: the types bulk, L0,
L1, L2, R0, R1, R2 in seed order; eps*_t = 3.29e-4 for bulk and 9.87e-4 for each edge type (REG Sec. 1); alpha_type =
1e-9 and alpha_look = 1e-9/3; seed = seed_base + 10^6 x i_t + chunk (REG Sec. 4).  A design without "test_thresholds":
true that differs from them is a verification failure.

Self-check of each type's looks (before any record is read): looks j = 1, 2, 3; n_j = chunks_j x chunk, the chunks
increase and the last look equals the type's n_max; c_j = kmax(n_j, eps*_t, alpha_look), the largest k whose exact
one-sided Clopper-Pearson upper bound at confidence 1 - alpha_look is <= eps*_t (equivalently BinomCDF(k; n_j, eps*_t)
<= alpha_look); the type's union sum_j BinomCDF(c_j; n_j, eps*_t) <= alpha_type (intersection-union test: alpha_type per
type, alpha_look per look).  A TEST design with "test_thresholds": true states its c_j directly; both checks are then
printed as information only.

Per type t (index i_t in seed order), reading RESDIR/c104_<t>_c<chunk:05d>.jsonl for chunk = 0, 1, 2, ... in registered
order, the complete registered-order prefix (the longest run of complete chunks 0, 1, ...):
- with --sums SUMS (the merge's OUTDIR.SHA256SUMS, sha256sum format with bare names): every chunk file opened must be
  listed there under its name with its sha256, so the analysis reads only the merged and listed input;
- a chunk is complete when its file holds exactly `chunk` newline-terminated lines and nothing after the last newline;
  fewer lines (or a trailing fragment) end the prefix; more lines are a verification failure;
- every line of a complete chunk is verified: a JSON object with seed = seed_base + seed_step_type x i_t + chunk index,
  s = 0 .. chunk - 1 in file order, type t, and q, L, R (Rm, mband where present) equal to the design's; a normal record
  carries boolean flag and long; a stall line {"q","L","R","type","seed","s","stalled":true,"flag":true} must carry
  flag true; (seed, s) never repeats over the whole analysis;
- bad iff flag is true or long is true (a stall line is bad);
- look j is reached when the prefix holds chunks 0 .. chunks_j - 1; then k_j = the bad count over them: accept at the
  first look with k_j <= c_j (chunks beyond the accepting look are never read: an accepted type's count is never taken
  beyond its accepting look);
- futility: a type not yet accepted fails at the first prefix length whose bad count exceeds its c_3 (the last look's
  threshold); since counts only grow, no later look could accept it.  Chunks after the failure point are read only as
  far as the kit's log names a later prefix (to check that claim).
Prints, per type and reached look, n_j, k_j, c_j and the Clopper-Pearson upper bound at 1 - alpha_look; a verdict line
"VERDICT <type> ACCEPT <j>" / "VERDICT <type> FAIL <prefix chunks>" / "VERDICT <type> UNDECIDED <prefix chunks>"; and
the certificate's verdict: accepted iff every type is accepted at some look.

--kit-log DECISIONS.log: the kit's decisions (the look program's decisions.log), one per line, "<iso-utc> <type> <j>
accept|continue|fail" for a look and "<iso-utc> <type> F<m> fail" for a futility stop on a complete prefix of m chunks.
They must be exactly the decisions this analysis makes: a continue at a reached look with c_j < k_j <= c_3; an accept at
this analysis' accepting look; a fail either at a reached look with k_j > c_3 or as F<m> with m chunks complete, at or
after the first prefix whose count exceeds c_3 and before any look this analysis would decide otherwise; every look this
analysis reaches before its decision appears in the log, the log's entries for a type are in order and end at its
decision, and the log names no type, look or prefix this analysis cannot reproduce.  Futility ends the certificate, so
once the kit has failed a type it decides nothing more: a type the kit then left without a decision (and without its
later looks) is not a mismatch, but every decision the kit did log must still be reproduced.

Exit codes: 0 accepted; 4 not accepted (a type failed: futility ends the certificate); 3 verification failure (the
design's self-check, a record or the SUMS list); 5 kit-log mismatch; 6 incomplete (no type failed and some type is
undecided).
usage: an_cert_c104.py FINAL.json RESDIR [--sums SUMS] [--kit-log DECISIONS.log]"""
import sys, os, json, math, hashlib
from scipy.stats import binom
from scipy.optimize import brentq

REG_TYPES = ["bulk", "L0", "L1", "L2", "R0", "R1", "R2"]
REG_EPS = {"bulk": 3.29e-4, **{t: 9.87e-4 for t in REG_TYPES[1:]}}
REG_A_TYPE, REG_A_LOOK, REG_STEP = 1e-9, 1e-9 / 3, 1_000_000


def cp_upper(k, n, alpha):
    """exact one-sided Clopper-Pearson upper bound at confidence 1 - alpha: the p with P(Bin(n, p) <= k) = alpha"""
    if k >= n:
        return 1.0
    la = math.log(alpha)
    f = lambda p: binom.logcdf(k, n, p) - la
    lo, hi = 1e-300, 1.0 - 1e-16
    if f(lo) < 0:                                 # P(Bin(n, 0+) <= k) = 1 > alpha always; guard only
        return 0.0
    return brentq(f, lo, hi, xtol=1e-18, rtol=1e-14, maxiter=500)


def kmax(n, eps, alpha):
    """the largest k with BinomCDF(k; n, eps) <= alpha (= CP upper bound <= eps), or -1 if there is none"""
    la, k = math.log(alpha), -1
    while k + 1 <= n and binom.logcdf(k + 1, n, eps) <= la:
        k += 1
    return k


class VerifyError(Exception):
    pass


def main():
    args = sys.argv[1:]
    opt = {}
    for o in ("--kit-log", "--sums"):
        if o in args:
            i = args.index(o)
            if i + 1 >= len(args):
                print(__doc__.strip().splitlines()[-1])
                sys.exit(2)
            opt[o] = args[i + 1]
            del args[i:i + 2]
    if len(args) != 2:
        print(__doc__.strip().splitlines()[-1])
        sys.exit(2)
    kit_log, sums_p = opt.get("--kit-log"), opt.get("--sums")
    dpath, resdir = args
    d = json.load(open(dpath))
    q, L, R = float(d["q"]), int(d["L"]), int(d["R"])
    Rm, mband = d.get("Rm"), d.get("mband")
    types, ch = list(d["types"]), int(d["chunk"])
    n_max = {t: int(d["n_max"][t]) for t in types}
    looks = {t: sorted(d["looks"][t], key=lambda x: int(x["j"])) for t in types}
    eps = {t: float(d["eps_star"][t]) for t in types}
    a_type, a_look = float(d["alpha_type"]), float(d["alpha_look"])
    sbase, sstep = int(d["seed_base"]), int(d["seed_step_type"])
    test_thr = d.get("test_thresholds") is True
    print(f"an_cert_c104: design {d.get('name', '?')} ({os.path.basename(dpath)}), q {q}, L {L}, R {R}, Rm {Rm}, mband {mband}; "
          f"types {' '.join(types)}; chunk {ch}; alpha_type {a_type:g}, alpha_look {a_look:.6g}; seed_base {sbase}, seed step "
          f"per type {sstep}; results {resdir}" + (f"; SUMS {sums_p}" if sums_p else ""))

    # --- self-check of the design: the REG's constants, then each type's looks
    bad_design = []
    if not test_thr:
        if types != REG_TYPES:
            bad_design.append(f"types {types} are not the REG's {REG_TYPES}")
        if any(eps.get(t) != REG_EPS[t] for t in REG_TYPES if t in eps) or a_type != REG_A_TYPE or a_look != REG_A_LOOK:
            bad_design.append("eps_star, alpha_type or alpha_look differ from the REG's")
        if sstep != REG_STEP:
            bad_design.append(f"seed step per type {sstep} != the REG's {REG_STEP}")
    for t in types:
        lk = looks[t]
        print(f"type {t}: n_max {n_max[t]:,}, eps* {eps[t]:g}")
        if [int(x["j"]) for x in lk] != [1, 2, 3]:
            bad_design.append(f"{t}: looks are not j = 1, 2, 3")
        prev, union = 0, 0.0
        for x in lk:
            j, n_j, m_j, c_j = int(x["j"]), int(x["n"]), int(x["chunks"]), int(x["c"])
            if n_j != m_j * ch:
                bad_design.append(f"{t} look {j}: n {n_j} != chunks {m_j} x chunk {ch}")
            if m_j <= prev:
                bad_design.append(f"{t} look {j}: chunks {m_j} not increasing")
            prev = m_j
            cdf = float(binom.cdf(c_j, n_j, eps[t]))
            union += cdf
            km = kmax(n_j, eps[t], a_look)
            u = cp_upper(c_j, n_j, a_look) if c_j >= 0 else float("nan")
            u1 = cp_upper(c_j + 1, n_j, a_look)
            print(f"  look {j}: n_j {n_j:,} ({m_j:,} chunks), c_j {c_j}, kmax(n_j, eps*, alpha_look) {km}, "
                  f"BinomCDF(c_j; n_j, eps*) {cdf:.4g}, CP(c_j) {u:.7g}, CP(c_j + 1) {u1:.7g}, margin eps* - CP(c_j) "
                  f"{eps[t] - u:.3g}")
            if km != c_j and not test_thr:
                bad_design.append(f"{t} look {j}: c_j {c_j} != kmax {km}")
        if lk and int(lk[-1]["n"]) != n_max[t]:
            bad_design.append(f"{t}: last look n {lk[-1]['n']} != n_max {n_max[t]}")
        print(f"  union sum_j BinomCDF(c_j; n_j, eps*) = {union:.4g} (<= alpha_type {a_type:g}: "
              f"{'yes' if union <= a_type else 'NO'})"
              + ("  [TEST thresholds: kmax and union printed as information only]" if test_thr else ""))
        if union > a_type and not test_thr:
            bad_design.append(f"{t}: union {union:.4g} > alpha_type {a_type:g}")
    if bad_design:
        print("VERIFICATION FAILURE (design self-check): " + "; ".join(bad_design))
        sys.exit(3)
    c3 = {t: int(looks[t][-1]["c"]) for t in types}
    look_m = {t: {int(x["j"]): int(x["chunks"]) for x in looks[t]} for t in types}

    # --- the merge's SUMS list
    sums = None
    if sums_p is not None:
        sums = {}
        for line in open(sums_p):
            if line.strip():
                h, n = line.rstrip("\n").split(None, 1)
                sums[n.strip().lstrip("*")] = h

    # --- the kit's log (read first: a futility claim F<m> beyond our failure point extends the reading)
    kit = None
    kit_errs = []
    if kit_log is not None:
        kit = {t: [] for t in types}
        for ln, line in enumerate(open(kit_log), 1):
            f = line.split()
            if not f or f[0].startswith("#"):
                continue
            if len(f) != 4 or f[1] not in kit or f[3] not in ("accept", "continue", "fail"):
                kit_errs.append(f"kit log line {ln} malformed: {line.strip()}")
                continue
            tok = f[2]
            if tok.isdigit() and int(tok) in look_m[f[1]]:
                kit[f[1]].append(("look", int(tok), f[3]))
            elif tok.startswith("F") and tok[1:].isdigit() and f[3] == "fail":
                kit[f[1]].append(("F", int(tok[1:]), "fail"))
            else:
                kit_errs.append(f"kit log line {ln} malformed: {line.strip()}")

    # --- per type
    seen = set()
    results = {}
    try:
        for it, t in enumerate(types):
            lk_t = looks[t]
            # how far the kit's failure claims reach (F<m>, or a look decided as a failure), so they can be checked
            kit_m = max([m if kind == "F" else look_m[t][m] for kind, m, dec in (kit or {}).get(t, []) if dec == "fail"] or [0])
            cum = [0]                                      # cum[P] = bad count over chunks 0 .. P - 1
            reached = []                                   # (j, n_j, k_j, c_j, decision)
            decision, at, P_f = None, None, None
            jn = 0                                         # index of the next look
            c = 0
            while True:
                if decision == "accept":
                    break
                if decision == "fail" and c >= kit_m:
                    break
                p = os.path.join(resdir, f"c104_{t}_c{c:05d}.jsonl")
                if not os.path.exists(p):
                    break
                b = open(p, "rb").read()
                if sums is not None:
                    nm = os.path.basename(p)
                    if nm not in sums:
                        raise VerifyError(f"{nm}: not listed in {sums_p}")
                    if hashlib.sha256(b).hexdigest() != sums[nm]:
                        raise VerifyError(f"{nm}: sha256 differs from {sums_p}")
                nl = b.count(b"\n")
                if nl > ch or (nl == ch and not b.endswith(b"\n")):
                    raise VerifyError(f"{os.path.basename(p)}: {nl} lines plus a fragment or more than {ch} records")
                if nl < ch or not b.endswith(b"\n"):
                    break                                  # an incomplete chunk ends the prefix
                seed = sbase + sstep * it + c
                nbad = 0
                for s, raw in enumerate(b.decode().split("\n")[:ch]):
                    try:
                        r = json.loads(raw)
                    except ValueError:
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: not JSON")
                    if not isinstance(r, dict):
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: not an object")
                    if r.get("seed") != seed or r.get("s") != s or r.get("type") != t:
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: seed/s/type {r.get('seed')}/{r.get('s')}/"
                                          f"{r.get('type')} != {seed}/{s}/{t}")
                    if r.get("q") != q or r.get("L") != L or r.get("R") != R:
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: q/L/R differ from the design")
                    if ("Rm" in r and r["Rm"] != Rm) or ("mband" in r and r["mband"] != mband):
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: Rm/mband differ from the design")
                    if r.get("stalled") is True:
                        if r.get("flag") is not True:
                            raise VerifyError(f"{os.path.basename(p)} line {s + 1}: a stall line without flag true")
                    elif not isinstance(r.get("flag"), bool) or not isinstance(r.get("long"), bool):
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: flag/long missing or not boolean")
                    if (seed, s) in seen:
                        raise VerifyError(f"{os.path.basename(p)} line {s + 1}: (seed, s) = ({seed}, {s}) repeated")
                    seen.add((seed, s))
                    nbad += 1 if (r.get("flag") is True or r.get("long") is True) else 0
                cum.append(cum[-1] + nbad)
                c += 1
                P = c                                      # prefix length now
                if decision is None:
                    if jn < len(lk_t) and P == int(lk_t[jn]["chunks"]):
                        j, n_j, c_j = int(lk_t[jn]["j"]), int(lk_t[jn]["n"]), int(lk_t[jn]["c"])
                        k = cum[P]
                        dec = "accept" if k <= c_j else ("fail" if k > c3[t] else "continue")
                        reached.append((j, n_j, k, c_j, dec))
                        jn += 1
                        if dec == "accept":
                            decision, at = "accept", j
                        elif dec == "fail":
                            decision, at, P_f = "fail", P, P
                    if decision is None and cum[P] > c3[t]:
                        decision, at, P_f = "fail", P, P
            results[t] = dict(decision=decision, at=at, P_f=P_f, P=c, cum=cum, reached=reached)
    except VerifyError as e:
        print(f"VERIFICATION FAILURE: {e}")
        sys.exit(3)

    # --- report
    for t in types:
        r = results[t]
        print(f"type {t}: complete registered-order prefix read: {r['P']} chunk(s) ({r['P'] * ch:,} samples)")
        for j, n_j, k, c_j, dec in r["reached"]:
            print(f"  look {j}: n_j {n_j:,}, k {k}, c_j {c_j}, CP upper bound at 1 - alpha_look {cp_upper(k, n_j, a_look):.7g} "
                  f"(eps* {eps[t]:g}) -> {dec}")
        if r["decision"] == "accept":
            print(f"VERDICT {t} ACCEPT {r['at']}")
        elif r["decision"] == "fail":
            print(f"  futility: the bad count over the complete prefix of {r['P_f']} chunk(s) is {r['cum'][r['P_f']]} > "
                  f"c_3 = {c3[t]}")
            print(f"VERDICT {t} FAIL {r['P_f']}")
        else:
            print(f"VERDICT {t} UNDECIDED {r['P']}")

    # --- the kit's log against these decisions
    if kit is not None:
        kit_stopped = any(dec == "fail" for t in types for _, _, dec in kit[t])     # the kit failed a type: run over
        for t in types:
            r, ent = results[t], kit[t]
            lk = {j: (k, c_j, dec) for j, n_j, k, c_j, dec in r["reached"]}
            ncomp = len(r["cum"]) - 1
            for kind, v, dec in ent:
                if kind == "look":
                    if v not in lk:
                        mv = look_m[t][v]                  # a failure seen first at a look past our failure point
                        if not (dec == "fail" and r["decision"] == "fail" and r["P_f"] <= mv <= ncomp and r["cum"][mv] > c3[t]):
                            kit_errs.append(f"{t}: kit decided look {v} ({dec}), which this analysis does not reproduce")
                        continue
                    k, c_j, mine = lk[v]
                    if dec != mine:
                        kit_errs.append(f"{t}: look {v}: kit {dec}, this analysis {mine}")
                else:                                      # F<m> fail
                    m = v
                    if m > ncomp:
                        kit_errs.append(f"{t}: kit futility on a prefix of {m} chunks, but only {ncomp} are complete")
                    elif r["decision"] != "fail" or m < r["P_f"] or r["cum"][m] <= c3[t]:
                        kit_errs.append(f"{t}: kit futility F{m} not reproduced (this analysis: {r['decision']} at {r['at']})")
                    elif any(look_m[t][j] <= m and lk[j][2] == "accept" for j in lk):
                        kit_errs.append(f"{t}: kit futility F{m} after an accepting look")
            # order, completeness and the final decision
            kit_looks = [v for kind, v, _ in ent if kind == "look"]
            if kit_looks != sorted(kit_looks) or len(set(kit_looks)) != len(kit_looks):
                kit_errs.append(f"{t}: kit look entries out of order or repeated: {kit_looks}")
            finals = [i for i, (kind, v, dec) in enumerate(ent) if dec in ("accept", "fail")]
            if len(finals) > 1 or (finals and finals[0] != len(ent) - 1):
                kit_errs.append(f"{t}: kit entries after its decision or more than one decision")
            mine_looks = [j for j, n_j, k, c_j, dec in r["reached"]]
            kit_final = ent[finals[0]][2] if finals else None
            if kit_final is None and kit_stopped:
                continue                                   # the kit stopped at another type's futility
            for j in mine_looks:
                if j not in kit_looks and not (r["decision"] == "fail" and lk[j][2] == "fail"
                                               and any(dec == "fail" for _, _, dec in ent)):
                    kit_errs.append(f"{t}: look {j} reached by this analysis is missing from the kit log")
            if kit_final != r["decision"]:
                kit_errs.append(f"{t}: kit decision {kit_final}, this analysis {r['decision']}")
            elif kit_final == "accept" and ent[finals[0]][1] != r["at"]:
                kit_errs.append(f"{t}: kit accepted at look {ent[finals[0]][1]}, this analysis at look {r['at']}")
        if kit_errs:
            for e in kit_errs:
                print("KIT-LOG MISMATCH: " + e)
            print(f"kit log {kit_log}: {len(kit_errs)} mismatch(es)")
        else:
            print(f"kit log {kit_log}: every decision reproduced")

    acc = [t for t in types if results[t]["decision"] == "accept"]
    fail = [t for t in types if results[t]["decision"] == "fail"]
    und = [t for t in types if results[t]["decision"] is None]
    if fail:
        print(f"CERTIFICATE NOT ACCEPTED: futility in {' '.join(fail)} (accepted: {' '.join(acc) or 'none'}; "
              f"undecided: {' '.join(und) or 'none'})")
    elif und:
        print(f"CERTIFICATE INCOMPLETE: undecided {' '.join(und)} (accepted: {' '.join(acc) or 'none'})")
    else:
        print(f"CERTIFICATE ACCEPTED: all {len(types)} types accepted at some look, confidence 1 - {a_type:g} per type "
              f"(intersection-union test)")
    if kit is not None and kit_errs:
        sys.exit(5)
    sys.exit(4 if fail else 6 if und else 0)


if __name__ == "__main__":
    main()
