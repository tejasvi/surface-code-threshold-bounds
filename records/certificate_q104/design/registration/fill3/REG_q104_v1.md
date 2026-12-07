# REG_q104: registration of the q = .104 certificate (REDACTED_NAME; TEMPLATE v9, 9 Nov 2026)

TEMPLATE. Every design-dependent value is an upper-case token in double braces. A fill program (Sec. 10) writes all
tokens from the Command 2'' output, cert_rule_q104_v6c.py's record, the frozen gate lists, the seed draw record and the
kit manifest; nobody types a value. A read-only compare then checks the filled text against those sources before
REDACTED_NAME's review and the freeze. The structure follows REG_q103_D6 v6 (REDACTED_SHA). Its rule is RULE_q104_v6: freeze 1c
(REDACTED_SHA) and freeze 2 (REDACTED_SHA), both OTS-stamped.
v2 = v1 (REDACTED_SHA) with REDACTED_NAME B4.141 (m1-m5, Q1, Q3, n1-n3) and REDACTED_NAME's notes of 8 Nov (TOKENS source, the reviewer
slot, the scope). v3 = v2 (REDACTED_SHA) with REDACTED_NAME B4.142: r1, the kit manifest freezes before the fill; n1, the
[internal cost accounting omitted]
and full-record spot check restored (Sec. 7, 8); K1, the metering fail-safe (Sec. 6); k3, the exact launch order with
[internal cost accounting omitted]
(Sec. 6, 8), all values from REDACTED_NAME's slot file. v6 = v5 (REDACTED_SHA) with REDACTED_NAME B4.146 s1: a box meter that never gives a
good reading counts from the launch. v7 = v6 (REDACTED_SHA) with REDACTED_NAME B4.150 (G1: C-G3 at q = 0.102 by design; R1: the
lean spot replay replaces the full-record spot check), the gate geometries confirmed to REDACTED_NAME (C-G1/C-G2 at the registered
(L, R), C-G3 at (24, 35)) and the one-source note on the fail-safe ages. v8 = v7 (REDACTED_SHA) with REDACTED_NAME B4.155 m1 (the
D7 sum in Sec. 0 names its worst-case term) and REDACTED_NAME's word of 9 Nov 09:09Z (C-LOOKTEST's harness v2 and its disclosure,
Sec. 5 and 8). v9 = v8 (REDACTED_SHA) with REDACTED_NAME B4.157: the order used for the box gates (Sec. 5, 9) and role C's V3/V4
re-run (Sec. 5). v1-v8 stay as they were. Labels: REG (binding once frozen), ESTIMATE, FILL (written by the program).

## 0. Design and review (REG + FILL)
- Selected by Command 2'' (cert_rule_q104_v6c.py REDACTED_SHA256) on the pilot and Stage 2 records; output
  REDACTED_PATH/cert104/s2/analysis_20261109T072252Z/c2.out (sha256 REDACTED_SHA256). Its last line, verbatim: "DECISION: L = 472 (R = 707), bulk n = 200000, edge n = 60000 per type, risk 0.056; worst case $5,088, total $9,365 <= $10,000: to REDACTED_NAME for GO, then into REG_q104".
- Design: L = 472, R = Rm = 707 (1.5L - 1), mband = 708; bulk n = 200,000; n = 60,000 for each of the six
  edge types; modelled fail risk 0.056 (<= .07, D4').
- Cost (rule D5, the cap check as registered at selection): worst case, every type to n_max: 1011 box-h,
  $5,088 all-in (this already carries D5's 1.10 and $50). D7 at selection: worst case $5,088 + spent
  [internal cost accounting omitted]
  $9,365 <= $10,000. Command 2'' adds the unrounded terms and rounds each figure to the dollar, so the rounded
  terms can differ from the rounded total by $1.
- Structure review (>100 core-h): REDACTED_NAME (structure owner), 30 min, after the fill and before the freeze (REDACTED_NAME's slot, the REG_q103 arrangement), before the freeze.

## 1. The statement the certificate supports (REG + FILL; the Thm 2.5 analogue, for REDACTED_NAME)
Theorem Q104 (optimal decoding at p = 0.104).
- L = 472 and R = 707 = 1.5L - 1 are the block side and the window radius of the registered program, so
  D = 4 + floor(2R/L) = 6.
- For w >= 1 and d >= 41L + 1 = 19353, put n_x = max(6, ceil(w/L)) and n_y = floor((d - 1)/L).
- With confidence 1 - 10^-9, under the conditions (V6), (Hcov) and (Bin) below, for every p in [0, 0.104], every w >= 1
  and every d >= 19353:

  P_ML(P_{d,w}, p) <= 40 n_x e^{-0.1 (n_y - 40)} + 4.09 x 10^4 n_x e^{-0.015 (n_y - 40)}

  (REDACTED_NAME's theoremB_q104_TE, b808889, TE_AUDIT_M3 CONFIRMED: the bulk type at eps <= 3.29e-4 and each of the six edge
  types L0, L1, L2, R0, R1, R2 at eps <= 9.87e-4, kappa = 3).
- So, under these conditions and with this confidence, the optimal threshold of the planar code under independent bit
  flips is at least 0.104.
Conditions (f1c A l.51, REDACTED_NAME B4.94), and what meets each:
- W >= 1 and H >= 41 L: the statement's domain, w >= 1 and d >= 41L + 1 = 19353 (a design fact; the fill computes
  19353 from L).
- (V6): as in paper Sec. 2.4, for the registered program of Sec. 2-3. Met by C-V6 (host00, the small geometries) and
  C-V6@472 (boxes, the registered (L, R)).
- (Hcov): as in paper Sec. 2.4, for the registered program. Met by the V-suite rerun on that program (C-V1, C-V2, C-V5r2;
  C-V3 and C-V4 at (24, 35)) and by the patch fact of REG_q102 Addendum 2 with the registered L: each sample's patch
  contains every edge its bad event depends on.
- (Bin), sequential form: for each type t in seed order (bulk, L0, L1, L2, R0, R1, R2), the bad indicators of t's samples,
  in registered order, are i.i.d. Bernoulli(eps_t), eps_t being the probability that t's reference block is bad at
  p = 0.104. Met by the design: one seed per chunk from the registered block (Sec. 4), the registered order, and the patch
  fact above.
Confidence (an intersection-union test at alpha = 1e-9 per type, f1c A l.54; as REG_q103 v6 R7):
- If some type t* has eps_t* > eps*_t* (3.29e-4 bulk, 9.87e-4 edges), a false certificate needs t*'s own test to accept at
  some look, which has probability at most sum_j BinomCDF(c_j; n_j, eps*_t*) <= 10^-9 (Sec. 4). So the experiment accepts
  falsely with probability at most 10^-9, with no split over the seven types (Berger 1982); the confidence is 1 - 10^-9.
Flip-probability rounding (FILL; as REG_q103 Sec. 1): flips are rng.random(m) < q on float64. The flip probability
exceeds 0.104 by 9.24e-17; PatchR's bulk patch has m = 72L^2 - 12L = 16,034,784 edges, so each eps_t moves by less than
1.48e-09, below the smallest acceptance margin eps*_t - CP(c_j) of Sec. 4 (2.68e-06).
- eps_hat after acceptance, and its Lean instance, follow REG_q103 Sec. 1 (CONSTS_HAT pattern).

## 2. The program (REG)
- B1d's driver on the mpk2 tree at q = 0.104, (L, R) = (472, 707), Rm = R, mband = R + 1, K = 3 window threads, as the
  pilot and Stage 2 ran it (f1c Sec. B, C).
- The look program look_c104.py (sha256 REDACTED_SHA256), the merge program merge_c104.py (sha256 REDACTED_SHA256;
  the m1 record-wise merge) and the analysis program an_cert_c104.py (sha256 REDACTED_SHA256; Sec. 7) are the kit's, pinned by
  sha in the FINAL; C-LOOKTEST tests that look program.

## 3. Engine and platform (REG + FILL)
- Engine: the mpk2 tree, f1c A l.58: SHA256SUMS REDACTED_SHA, FREEZE REDACTED_SHA, BUILD REDACTED_SHA; base tree for
  V1-final: REDACTED_NAME/cert102/code_q102 (btree_code_r2 mode).
- Platform: each box's platform record matches the kit's (C-PLAT); the V1 canary on each box before its first chunk
  (C-CAN: v1_replay_r 0.102 8 15 15 16 60 777 = v1r ee9768c2, v1r2 c619cb73).
- Boxes: 20 (host01, host03, host05, host06, host07, host08, host09, host10, host11, host12, host13, host14, host15, host16, host17, host18, host19, host20, host21, host22): the Stage 2 fleet (REDACTED_NAME's slot). MemoryMax and jobs per box from C-G6@472.

## 4. The experiment (REG + FILL)
- Types, in seed order: bulk, L0, L1, L2, R0, R1, R2 (i_t = 0..6).
- Sizes and looks (f1c A l.55; D4'): n_max = 160 ceil(1.25 n / 160); looks n_1 / n_2 / n_3 = n_max x 1/2, 3/4, 1; chunks
  of 40.

| type | n | n_max | chunks | looks n_1 / n_2 / n_3 | c_1 / c_2 / c_3 | sum_j BinomCDF(c_j; n_j, eps*_t) |
|---|---|---|---|---|---|---|
| bulk | 200,000 | 250,080 | 0 .. 6,251 | 125,040 / 187,560 / 250,080 | 7 / 19 / 32 | 4.78e-10 |
| L0, L1, L2, R0, R1, R2 (each) | 60,000 | 75,040 | 0 .. 1,875 | 37,520 / 56,280 / 75,040 | 5 / 15 / 27 | 4.58e-10 |

- D4 and D4' fix one edge n, hence one row. The six edge types are still six separate tests: each has its own seeds,
  counts, looks, acceptance and futility, and nothing is pooled across types.
- c_j = kmax(n_j, eps*_t, 1e-9/3): the largest k whose exact one-sided Clopper-Pearson upper bound at confidence
  1 - 10^-9/3 is <= eps*_t. Each sum is <= 1e-9 (the fill program checks it; the compare recomputes it exactly).
- Acceptance, per type and sequential (as REG_q103 Sec. 4): type t is accepted at the first look j with k_t(n_j) <= c_j,
  and its sampling stops; an accepted type's count is never taken beyond its accepting look. The certificate is accepted
  when all seven types are accepted. Futility: a type not yet accepted fails when the bad count over its complete
  registered-order prefix exceeds c_3; one failed type fails the certificate.
- A sample: i.i.d. flips at p = 0.104 on the PatchR patch at (L, R); bad = flag or long (reach >= L); stall lines count as
  bad (f1c Sec. B).
- Seeds (REG; the REG_q103 method, in this order: draw, C-SEED, fill, compare, review, freeze):
  - seed = seed_base + 10^6 x i_t + chunk;
  - seed_base is drawn BEFORE the fill, from OS entropy (secrets.randbits(52) x 1000 + 7), and redrawn until
    [seed_base, seed_base + 7 x 10^6) is disjoint from every range in REDACTED_NAME/m103/an/mseed_20261108T141719Z/seed_list_m103.tsv
    (50 ranges), from the margin study's arms [9,810,600,000, 9,812,807,499] and from every range added before the
    freeze. Every draw is recorded. Then C-SEED audits the block by REDACTED_NAME's method. A clash found before the freeze means
    a recorded redraw and a new C-SEED; the block is fixed at the freeze.
  - FILL: seed_base = 3,085,840,375,872,320,007 after 1 draw(s); draw record REDACTED_PATH/cert104/c104/seed/seed_record_c104_20261109T073842Z.json (sha256 REDACTED_SHA256).
  - C-SEED also stays a launch gate (Sec. 8).
- A failure ends this registration; a new attempt is a new registration with fresh seeds.

## 5. Validations before launch (REG)
- On the host00, before the FINAL freeze, on the snapshot the kit manifest REDACTED_PATH/cert104/c104/kit_manifest/SHA256SUMS_c104_kit.txt (SHA256SUMS sha256
  REDACTED_SHA256) freezes after C-SEED and before the fill: C-V1, C-V2, C-V5r2 and C-V6 at q = .104 on the mpk2 tree
  via vrun_r2 (the small geometries, R = 1.5L - 1), with output hashes in the FINAL; C-KITTEST (the kit TEST); and, after
  the fill and compare, C-LOOKTEST (the pinned look program's TEST at the registered sizes and c_j). C-FREEZE checks the
  snapshot match.
- C-LOOKTEST's harness (REDACTED_NAME's word of 9 Nov 09:09Z): REDACTED_NAME's c104/looktest_tools/test_look_c104_v2.py (sha256
  REDACTED_SHA256), run on the frozen look and analysis programs of
  Sec. 2 and listed in this REG's freeze manifest. Disclosure: the kit's own harness, kit/test_look_c104.py, failed its
  stall case at the registered sizes. That case put one stall line before look 1 and expected a continue, which holds
  only when edge c_1 = 0 (true at the harness's synthetic sizes); here edge c_1 > 0 (Sec. 4), and the look program
  rightly accepted. v2 changes only that case (c_1 bad samples plus the stall line). The FAIL verdict is kept in
  c104/gates_failed/20261109T090900Z/; the kit and its stamped manifest are unchanged.
- On the boxes, after Command 2'' and the kit-manifest freeze, before or after the freeze of this REG, and before the
  FINAL: the gate sessions for every run-scope box gate of Sec. 8; and on each box before its first chunk, C-PINS, C-PLAT
  and C-CAN.
- Role C's V3/V4 re-run (REDACTED_NAME B4.157): in run 1 on host08, the frozen kit's role C started the driver gate's scopes
  beside the phase, and psched refused the phase because those scopes were already loaded. C-V3 and C-V4 were re-run on
  host07 by REDACTED_NAME's c104/gaterun_v2/drive_gc104_c3.sh (sha256
  REDACTED_SHA256) and gate_session_c104_c3.sh (sha256
  REDACTED_SHA256), with the same 32-job list (sha256
  df1757d957cf80c8c17c726bfff779db48a390561b2e25cd1db402c5fb9052c8) and the frozen gate kit unchanged; run 1's C-G1, C-G2
  and C-G3 verdicts are kept.

## 6. Run rules (REG; as the pilot and Stage 2, f1c Sec. B)
- Complete chunks only; reruns with the same seeds; the stall line counts as flagged and long; 3 attempts for other
  failures; g8's narrow kit-fault rule (REG_q103 Sec. 6); copies of a chunk merged by the m1 record-wise check (a
  difference outside t_pw and maxrss_mb = determinism STOP).
- Launch order (REDACTED_NAME B4.144 k3): chunk c of type t, with N_t = n_max,t / 40 the type's chunk count, launches in
  increasing c / N_t compared as exact fractions, ties by seed order (bulk, L0, L1, L2, R0, R1, R2). So every type advances
  toward its looks in proportion to its own size. The order is fixed before launch; the box share is kit-side, as in B1c
  and B1d.
- Hold-back (as REG_q103 Sec. 6): no chunk of type t beyond look j's boundary is launched until the keeper posts that
  look's decision for t. Continue releases the type; accept stops it.
- Halt (REG; REDACTED_NAME B4.141 m3 and REDACTED_NAME's word of 18:33Z, f1c A l.60-61). With RUN_BOX = $4.53 x the run's box-h so far
  (the cost_END method), the run halts for a report at the first of:
  - [internal cost accounting omitted]
    either side. $5,088 already holds D5's 1.10, so this halt fires when the run passes the modelled worst case
    by 10%;
  - [internal cost accounting omitted]
    [internal cost accounting omitted]
    [internal cost accounting omitted]
    [internal cost accounting omitted]
    as a reserve so the work after the run (Lean instance, audit, report) stays inside the owner's $10k all-in.
  - [internal cost accounting omitted]
    every tick. Either one reaching a threshold halts the run.
  - After a halt: main reports. A resume needs REDACTED_NAME's GO within the cap, or the owner's above it. Looks, c_j and seeds do
    not change.
  - Fail-safe (REDACTED_NAME B4.144 K1; values REDACTED_NAME's): the run also halts for a report when the last good box-cost reading in
    the session table is older than 1 h (with no good reading since the launch, the age counts from the launch),
    [internal cost accounting omitted]
    above can only act on fresh measurements, so a metering gap stops the run rather than letting it run blind. The FINAL
    carries both ages (REDACTED_NAME's slot values), and the keeper takes them from the FINAL, so the REG and the kit have one
    source.
- A look is taken only on complete registered-order prefixes.

## 7. Analysis and reporting (REG)
- The pinned look program decides acceptance per type from the merged records during the run.
- The analysis command (REG_q103 v6 Sec. 7; REDACTED_NAME B4.144 A1): the analysis program an_cert_c104.py (sha256 REDACTED_SHA256;
  seven types, sequential form) and its command line are written into the FINAL JSON before launch. It:
  - verifies every chunk (record count, seeds, duplicates) up to each type's accepting look;
  - recomputes each type's looks from the chunk files in registered order, counting an accepted type only up to its
    accepting look, and asserts that the kit's look decisions match;
  - prints, per type and look, n_j, k_t(n_j), c_j and the CP upper bound at 1e-9/3, and the per-type union check
    sum_j BinomCDF(c_j; n_j, eps*_t) <= 1e-9;
  - accepts iff every type was accepted at some look. A type fails (futility, Sec. 4) when the bad count over its complete
    registered-order prefix exceeds c_3, a count the analysis program recomputes from the files without the kit's
    decision log.
- Bad samples are replayed from seed on a second box (as at q = .103).
- Spot replay (REDACTED_NAME B4.150 R1; q = .104's records are all lean, so there is no full-record subset): one spot sample per
  type, s = 0 of chunk 0, is replayed on a box that holds no copy of its chunk and compared on every lean field except
  t_pw and maxrss_mb.
- The report gives counts, looks, bounds, seeds and replays, then eps_hat and the sharper constants (Sec. 1), then the Lean
  inputs (acceptance arithmetic per look, CP bounds, the union sums, constants), and the cost.
- After acceptance: eps_hat per type and the Lean instance (CONSTS_HAT pattern), the audit, REDACTED_NAME's review, then
  REDACTED_NAME's report. This registration's item runs through the plan note's Day 6-7 (analysis, Lean instance, audit, report);
  publishing paper v6 is a separate item, priced before the owner's word.

## 8. FINAL JSON and launch gates (REG + FILL)
The kit's FINAL JSON records the design, the pins, seed_base, the look, merge and analysis programs' shas, the analysis
command line and every gate's PASS line. REDACTED_NAME's launcher refuses to start unless EVERY entry below has its PASS file. The machine-readable list
(launch_gates_q104.json) is generated from this table at the freeze, carries f1c's names as aliases (C-V1-final for
C-V1F@472, C-g8 for C-G8), and is scanned against this text (scan_gate_tokens_v2: 0 UNMAPPED, marks with reasons). q =
.103's launcher never checked V6 at the registered (L, R) or G1-G3; each is a named entry here.

| name | where, when | what it checks |
|---|---|---|
| C-FREEZE | run, pre | this REG's manifest and the kit's manifest (REDACTED_SHA256) exist, each with an OTS stamp of its own digest |
| C-SEED | run, pre | the drawn seed block is disjoint from every used range (REDACTED_NAME's audit; rg -uu over qec_threshold, archives streamed) |
| C-V1 | host00, pre-freeze | V1 at q = .104 on the mpk2 tree via vrun_r2; output hashes in the FINAL |
| C-V2 | host00, pre-freeze | V2 at q = .104, as C-V1 |
| C-V5r2 | host00, pre-freeze | V5r2 at q = .104, as C-V1 |
| C-V6 | host00, pre-freeze | V6 at q = .104 on the mpk2 tree, as C-V1 |
| C-KITTEST | host00, pre-freeze | the kit TEST on the kit manifest's snapshot |
| C-LOOKTEST | host00, pre-freeze | the pinned look program (REDACTED_SHA256) at the registered sizes and c_j, after the fill and compare, by harness v2 (Sec. 5) |
| C-V3 | run, pre (boxes) | V3 at q = .104, (24, 35) |
| C-V4 | run, pre (boxes) | V4 at q = .104, (24, 35) |
| C-V1F@472 | run, pre (boxes) | V1-final at (472, 707): the mpk2 tree's 21 lines hash equal to the base tree's |
| C-V6@472 | run, pre (boxes) | V6's gauge test at (472, 707), eng code_r2: 21 samples, 0 mismatches |
| C-G1 | run, pre (boxes) | driver equivalence at (472, 707), q = .104, as REG_q102 Addendum 3 |
| C-G2 | run, pre (boxes) | resume at (472, 707), q = .104, as REG_q102 Addendum 3 |
| C-G3 | run, pre (boxes) | the tree's stall gate, unchanged: q = 0.102 at (24, 35) (the scheduler's watchdog and stall path) |
| C-G6@472 | run, pre (boxes) | the driver gate with K = 3 at (472, 707): 7 types x 3 samples; MemoryMax per type and jobs per box |
| C-V1K3@472 | run, pre (boxes) | K = 3 against single thread at (472, 707): 21 records on two boxes hash equal |
| C-G8 | run, pre (boxes) | the g8 re-test (scheduler stop and kill) on the certificate kit |
| C-PINS | box, every box | the mpk2 tree's shas: SHA256SUMS REDACTED_SHA, FREEZE REDACTED_SHA, BUILD REDACTED_SHA |
| C-PLAT | box, every box | the platform record's digests equal the kit's |
| C-CAN | box, every box | the V1 canary equals the frozen references (v1r ee9768c2, v1r2 c619cb73) |

- Verdict forms: REDACTED_NAME's, as for the pilot and Stage 2, agreed before the freeze. Every geometry-bearing line names its
  point, so the launcher cannot take a verdict from another one: q=0.104 L=472 R=707 Rm=707 mband=708 for the
  registered geometry (C-G1, C-G2, C-G6, C-V1F, C-V1K3, C-V6 at L); L=24 R=35 for C-V3 and C-V4 (at q = 0.104); and
  q=0.102 L=24 R=35 for C-G3, which runs the tree's stall gate unchanged. C-V5r2's line prints its measured worst value
  next to the 1e-10 tolerance (REDACTED_NAME B4.148).
- Launch condition (REDACTED_NAME's, checked by REDACTED_NAME's launcher besides the list above): the launcher refuses unless REDACTED_NAME's newest
  [internal cost accounting omitted]

## 9. Order of work before the launch
1. Command 2'' runs; REDACTED_NAME sends the fill GO.
2. REDACTED_NAME draws seed_base (recorded); C-SEED audits it (a clash: a recorded redraw, then C-SEED again).
3. REDACTED_NAME freezes the kit manifest (the kit, the look program, the merge program); C-V1, C-V2, C-V5r2, C-V6 and C-KITTEST
   run on that snapshot.
4. fill_reg_q104.py writes REG_q104_v1.md and its fill record, reading the frozen kit manifest; the compare script checks
   it (Sec. 10); then C-LOOKTEST runs on the snapshot at the filled sizes and c_j.
5. The box-gate sessions (Sec. 5, 8), after Command 2'' and the kit-manifest freeze, before or after the freeze of this REG.
6. REDACTED_NAME's review and the structure review; the freeze of REG_q104 and its OTS stamp; the gate list generated and
   scanned.
7. The FINAL JSON, after both the box gates and the freeze; REDACTED_NAME's GO; the first chunk (each box first passes C-PINS,
   C-PLAT and C-CAN).

## 10. Fill program and compare (REG for the procedure)
- fill_reg_q104.py reads, and nothing else: the Command 2'' output file ("selected:" and "DECISION:" lines); the
  --tokens file and T_REST exactly as cert_rule_q104_v6c.py reads them (one source); the pilot and Stage 2 cost_END files
  Command 2'' used; launch_gates_f1c.json (P-PINS and P-CAN pass regexes); the seed draw record; the kit manifest (the
  look, merge and analysis programs' names and shas); REDACTED_NAME's slot file (BOXES, STRUCT_REVIEW, FS_BOX_AGE, FS_TOK_AGE,
  TOKSINCE_MAX_AGE). It writes REG_q104_v1.md (a new
  file) and a fill record listing each token, its value and its source line.
- [internal cost accounting omitted]
  [internal cost accounting omitted]
- Computed by the program, not typed: R = 1.5L - 1, MBAND = R + 1, D_MIN = 41L + 1, n_max, the chunk ranges, the looks,
  c_j (kmax at 1e-9/3), the union sums, M_EDGES, Q_EXCESS (exact, from the float64 nearest 0.104 and the 2^-53 grid),
  ROUND_SHIFT and MIN_MARGIN.
- The compare (a second, independent script): no double-brace token remains; every value equals its source (the
  "selected:" line's n, n_max, looks and c; the DECISION line's L, R, risk, worst case and total; tokens recomputed from
  the --tokens file and T_REST); c_j and the union sums recomputed in exact arithmetic (mpmath at 60 digits); the pins
  equal both the gate lists' and f1c A l.58's (REDACTED_SHA, REDACTED_SHA, REDACTED_SHA); the canary equals the gate list's. Any
  mismatch blocks the freeze.
