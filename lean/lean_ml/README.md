# QECML: Lean proofs for the optimal threshold of the planar surface code

This Lean 4 project contains the formal proofs for the paper "Certified lower bounds on the optimal-decoding threshold
of the surface code", version 6.0. For the planar surface code with independent bit flips (one error sector), it bounds
the failure probability of maximum-likelihood decoding and shows that the optimal threshold is at least 0.105 (the
paper's Theorem 2.5), under conditions (V6), (Hcov) and (Bin) of the paper, with confidence 1 - 1e-9. Lean checks the
bound for every L ≥ 2, but only at the registered parameters: the level set M3c, level parameter a1 = 16 and a
window radius R with L ≤ R < 1.5 L. The registered values are L = 650 and R = 974.
M3c names the registered level set: bulk 3.62e-4, each edge type at κ_e = 4.8 times it.
The project also contains the proofs for the other certificate of this version: threshold at least 0.104 with
confidence 1 - 1e-9 (bulk level 3.29e-4, edge types at 3 times it). It contains the proofs for the earlier certificates
as well: threshold at least 0.103 (version 5.0 of the paper; bad-block level 3.29e-4 for every type), at least 0.102
(version 4.0) and at least 0.100 (versions 2 and 3). The paper, not Lean, proves that the rounding of the sampler's
flip probabilities does not change the confidence; each version of the paper does so for its own certificates.

## Build

Requirements: elan (the Lean toolchain manager). From the project root:

    bash scripts/build.sh

This downloads the prebuilt Mathlib, builds the library and prints the axioms of the main theorems, each of which
depends on `propext`, `Classical.choice` and `Quot.sound` at most. Lean version: 4.35.0-rc3 (`lean-toolchain`);
Mathlib: commit c55e6e786f49 (`lake-manifest.json`). The library has 345 modules under `QECML/`; 181 of them, under
`QECML/TwoD/STk/`, hold the level tables of the stacked construction and their kernel checks. The library contains no
`sorry`, no `axiom` declaration and no `native_decide`. A full build needs a machine with about 16 GiB of memory per
Lean process; the kernel checks of the level tables take most of the build time.

## Main theorems

Table 10 of the paper lists the Lean statements behind its main results, among them this version's certificates at
p = 0.105 and p = 0.104.

The certificate at p = 0.105, with type-dependent levels (the level set M3c):

- `QECML.theoremB_q105_M3c` (`QECML/TwoD/STQ105m.lean`): the bound
  `59 n_x e^{-0.1 (n_y - 40)} + 1.34e5 n_x e^{-0.015 (n_y - 40)}`, with `n_x = max(6, ⌈w/L⌉)`, for every width and
  every distance `d ≥ 41 L + 1`, from (V6), (Hcov), `⌊2R/L⌋ = 2`, `L ≥ 2`, and the per-type bound
  `S3Fam.HstatKCol 2 0.105 4.8 3.62e-4` at `p = 0.105`: the bulk reference block is bad with probability at most
  3.62e-4, each of the six edge reference blocks at most 4.8 × 3.62e-4 = 1.7376e-3.
- `QECML.threshold_q105_M3c` (`QECML/TwoD/STQ105m.lean`): under the same hypotheses, the threshold along the codes with
  w = d - 1. The kernel-checked level tables of the stacked construction store each level as an integer multiple of
  1e-6, so both proofs run at the edge level 1.738e-3 (κ_e = 869/181 ≥ 4.8) and use the fact that `HstatKCol` is
  monotone in κ_e (`S3Fam.HstatKCol_mono_kappa`).
- `QECML.pMLPlanar_tendsto_zero_subexp_q105_M3c` and `QECML.pMLPlanar_exp_decay_subexp_q105_M3c`
  (`QECML/TwoD/ThresholdWidthQ105M3c.lean`): the threshold at 0.105 along every width that grows subexponentially in
  the distance, polynomial widths included; the failure probability at every `p ≤ 0.105` tends to 0 and is eventually
  at most `e^{-H/(200 L)}`, where `H + 1` is the distance.
- `QECML.theoremB_certified_q105_M3c`, `QECML.threshold_q105_M3c_certified` (`QECML/TwoD/CertQ105.lean`) and
  `QECML.threshold_q105_M3c_width_certified` (`QECML/TwoD/ThresholdWidthQ105M3c.lean`): the confidence statements
  (Section 2.4 of the paper) for the registered sequential design. The bulk type is sampled in up to three looks of
  75,040, 112,560 and 150,080 samples, with cutoffs 1, 7 and 15; each edge type is sampled in looks of 12,560, 18,840
  and 25,120 samples, with cutoffs 0, 4 and 9. Each look is at level 1e-9 / 3, and a type is accepted at the first
  look at which its count is at most that look's cutoff. The binomial model of the counts, condition (Bin), is the
  hypothesis `hlaw`. Either the theorem's conclusion holds, or the probability that the design accepts every type is
  at most 1e-9. The argument is an intersection-union test in which each type is tested in the per-type union form
  `Σ_j F(c_j; n_j, ε_t) ≤ 1e-9` (`QECML.union_q105`). The general forms with activity flags per look are in
  `QECML/TwoD/CertQ105G.lean`, and the kernel checks of the looks in `QECML/CPQ105U.lean`.
- `QECML.obs_accept_q105`, `QECML.obs_first_q105`, `QECML.obs_cp_q105`, `QECML.theoremB_certified_q105_M3c_obs`,
  `QECML.threshold_q105_M3c_certified_obs`, `QECML.threshold_q105_M3c_width_certified_obs`, `QECML.cp_upper_q105_*` and
  `QECML.cp_tight_q105_*` (`QECML/TwoD/CertObservedQ105.lean`, `QECML/TwoD/ThresholdWidthQ105M3c.lean`): the accepted
  counts of Table 7 of the paper (bulk 4 at look 2; L0 2, L1 1, L2 2 and R0 2 at look 2; R1 0 and R2 0 at look 1). With
  these counts, the certified statements say that either the theorem's conclusion holds, or the observed outcome lies
  in the acceptance event and that event has probability at most 1e-9. The paper's abstract states the result as
  follows: The confidence of this experiment rests on three conditions: a binomial model of the counts of bad blocks,
  and two tested properties of the decoding program, namely that its output on each block depends only on the syndrome
  in the block's window and that it commutes with translations by whole blocks. Under these three conditions, the
  experiment certifies the bound at p = 0.105 with confidence 1 - 1e-9. So, under these conditions and with this
  confidence, the optimal threshold of the planar code under independent bit flips is at least 0.105. The quoted
  Clopper-Pearson upper bounds are valid and correctly rounded up.
- `QECML.chat_q105_*` (`QECML/CPQ105H.lean`): at each type's accepting look, the data-dependent level eps_hat of the
  accepted run passes the check `F(k; n, ε̂ - 3.1e-9) ≤ 1e-9 / 3`. Form A sets the bulk level ε_b to the least
  five-digit value at which the bulk type passes the same check at ε_b and every edge type passes it at 4.8 ε_b. Lean
  checks that ε_b = 3.6165e-4 (edge level 1.73592e-3) passes and that the next smaller five-digit value fails for the
  edge types R1 and R2.
- `QECML.S3Fam.h2dCol_ST` (`QECML/TwoD/STH2D.lean`): the failure bound of the auxiliary decoder (the paper's
  Theorem 5.3) with a level per block, at the bulk level 3.62e-4 and the edge level 1.738e-3 (κ_e = 869/181), with the
  constants of the first item.

The certificate at p = 0.104, with type-dependent levels (bulk 3.29e-4, edge types at 3 times it):

- `QECML.theoremB_q104_TE`, `QECML.threshold_q104_TE` (`QECML/TwoD/T2ColH2D.lean`): the bound
  `40 n_x e^{-0.1 (n_y - 40)} + 4.09e4 n_x e^{-0.015 (n_y - 40)}` and the threshold, from
  `S3Fam.HstatKCol 2 0.104 3 3.29e-4` (registered: L = 472, R = 707); `QECML/TwoD/ThresholdWidthQ104TE.lean` gives the
  threshold along subexponential widths.
- `QECML.theoremB_certified_q104_TE`, `QECML.threshold_q104_TE_certified` (`QECML/TwoD/CertQ104.lean`): the
  certificate's confidence statements for the registered design (bulk looks of 125,040, 187,560 and 250,080 samples
  with cutoffs 7, 19 and 32; edge looks of 37,520, 56,280 and 75,040 with cutoffs 5, 15 and 27), in the per-type union
  form (`QECML/TwoD/CertQ104TEU.lean`, `QECML/CPQ104U.lean`). The per-look forms are in `QECML/TwoD/CertQ104TEN.lean`
  and `QECML/CPQ104.lean`, and the general sequential forms in `QECML/TwoD/CertQ104TE.lean`.
- `QECML.obs_accept_q104`, `QECML.theoremB_certified_q104_TE_obs`, `QECML.threshold_q104_TE_certified_obs`,
  `QECML.cp_upper_q104_*` (`QECML/TwoD/CertObservedQ104.lean`): its accepted counts (Table 7 of the paper), and the
  eps_hat checks `QECML.chat_*` (`QECML/CPQ104U.lean`).

The certificate at p = 0.103 (version 5.0; these modules are unchanged):

- `QECML.theoremB_q103_main`, `QECML.threshold_q103_main` (`QECML/TwoD/HeadlineQ103.lean`): the bound
  `36 n_x e^{-0.1 (n_y - 40)} + 3.8e4 n_x e^{-0.015 (n_y - 40)}` and the threshold, from the bound 3.29e-4 on the seven
  bad-block probabilities at `p = 0.103`; `QECML/TwoD/ThresholdWidthQ103.lean` gives the threshold along
  subexponential widths, and `QECML/TwoD/CertQ103.lean` and `QECML/TwoD/CertObservedQ103.lean` give the certificate's
  confidence statements and accepted counts.

The certificates at p = 0.102, at p = 0.100 and under measurement errors (their modules are unchanged since version 5.0
of the paper): `QECML/TwoD/HeadlineQ102.lean`, `QECML/TwoD/ThresholdWidthQ102.lean`,
`QECML/TwoD/CertObservedQ102.lean`; `QECML/TwoD/HeadlineMain.lean`, `QECML/TwoD/ThresholdWidth.lean`,
`QECML/TwoD/HeadlineCert.lean`, `QECML/TwoD/CertObserved.lean`; `QECML/D1Observed.lean`. The paper's
certified-threshold theorem under measurement errors is proved in the separate development
`lean_d1` (namespace `QECD1`), which checks the same counts as `QECML/D1Observed.lean`.

Lemma 2.9 and Proposition 2.10 of the paper, which state that the failure probability is monotone in p and in the size,
have no row in Table 10. Their Lean statements are `QECML.pMLPlanar_mono_q` (`QECML/MonoQ.lean`) and
`QECML.pMLPlanar_mono_size` (`QECML/MonoSize.lean`).

`scripts/Axioms.lean` lists the main theorems above and the lemmas they rest on; 104 of the theorems it lists appear in
the next section.

## Statements that support no result of the paper

Some theorems of the library lie outside the dependencies of every result of the paper (the results in its Table 10,
Lemma 2.9 and Proposition 2.10). The two groups below list those of them that meet either of two conditions. The first
is that the final component of the theorem's name contains _certified or begins with one of theoremA, theoremB,
threshold, certified, cert_confidence, pMLPlanar_tendsto, pMLPlanar_exp_decay, pML3_ and d1B
(`scripts/unused/pattern.txt`); no theorem of this release begins with pML3_ or d1B. The second is that the README of
an earlier version names the theorem for that version's certificate, whatever the theorem is called
(`scripts/unused/rootsA.txt` quotes those READMEs). Group A holds the statements of the certificates at p = 0.100,
0.102 and 0.103 from earlier versions of the paper, as the READMEs of those versions present them, together with the
listed theorems these statements depend on. All Group A theorems lie in the 100 modules that this release carries over
byte for byte from the release of paper version 5.0. Group B holds the other listed theorems.

Group A:

- Statements that the READMEs of paper versions 2 and 3 name for the p = 0.100 certificate, and the listed theorems
  they depend on: `QECML.S3Fam.theoremA_of_hyps`, `QECML.S3Fam.theoremB_S3`, `QECML.S3Fam.theoremB_of_hyps`,
  `QECML.cert_confidence_A`, `QECML.cp_tight_k3`, `QECML.cp_tight_k6`, `QECML.cp_tight_k8`, `QECML.cp_tight_k9`,
  `QECML.cp_upper_k3`, `QECML.cp_upper_k6`, `QECML.cp_upper_k8`, `QECML.cp_upper_k9`, `QECML.obs_accept`,
  `QECML.obs_cp`, `QECML.pMLPlanar_exp_decay_of_concl`, `QECML.pMLPlanar_exp_decay_subexp`,
  `QECML.pMLPlanar_tendsto_zero_of_concl`, `QECML.pMLPlanar_tendsto_zero_poly`, `QECML.pMLPlanar_tendsto_zero_subexp`,
  `QECML.theoremB_a12_2Dproved`, `QECML.theoremB_a12_main`, `QECML.theoremB_a12_proved`, `QECML.theoremB_certified`,
  `QECML.theoremB_certified_familywise`, `QECML.theoremB_of_theoremA`, `QECML.thresholdConcl_of_theoremBConcl`,
  `QECML.threshold_a12_2Dproved`, `QECML.threshold_a12_general_certified`, `QECML.threshold_a12_general_familywise`,
  `QECML.threshold_a12_main` and `QECML.threshold_a12_proved`.
- Statements that the README of paper version 4.0 names for the p = 0.102 certificate, and the listed theorems they
  depend on: `QECML.S3Fam.h2d_K2`, `QECML.S3Fam.theoremB_K2`, `QECML.S3Fam.threshold_K2`, `QECML.cert_confidence_q102`,
  `QECML.cp_tight_q102_k11`, `QECML.cp_tight_q102_k12`, `QECML.cp_tight_q102_k13`, `QECML.cp_tight_q102_k3`,
  `QECML.cp_tight_q102_k6`, `QECML.cp_tight_q102_k8`, `QECML.cp_upper_q102_k11`, `QECML.cp_upper_q102_k12`,
  `QECML.cp_upper_q102_k13`, `QECML.cp_upper_q102_k3`, `QECML.cp_upper_q102_k6`, `QECML.cp_upper_q102_k8`,
  `QECML.obs_accept_q102`, `QECML.obs_cp_q102`, `QECML.pMLPlanar_exp_decay_of_conclQ102`,
  `QECML.pMLPlanar_exp_decay_subexp_q102`, `QECML.pMLPlanar_tendsto_zero_of_conclQ102`,
  `QECML.pMLPlanar_tendsto_zero_poly_q102`, `QECML.pMLPlanar_tendsto_zero_subexp_q102`,
  `QECML.theoremB_certified_q102`, `QECML.theoremB_certified_q102_familywise`, `QECML.theoremB_q102_main`,
  `QECML.thresholdConclQ102_of_theoremQ102Concl`, `QECML.threshold_q102_general_certified`,
  `QECML.threshold_q102_general_familywise` and `QECML.threshold_q102_main`.
- Statements that the README of paper version 5.0 names for the p = 0.103 certificate, and the listed theorems they
  depend on: `QECML.S3Fam.certified_seqK_iut`, `QECML.S3Fam.h2d_E329`, `QECML.S3Fam.theoremB_E329`,
  `QECML.S3Fam.threshold_E329`, `QECML.cert_confidence_seq_iut`, `QECML.cert_confidence_seq_iut_unif`, `QECML.cp_q103`,
  `QECML.cp_tight_q103_L0`, `QECML.cp_tight_q103_L1_R0`, `QECML.cp_tight_q103_L2`, `QECML.cp_tight_q103_R1`,
  `QECML.cp_tight_q103_R2`, `QECML.cp_tight_q103_bulk`, `QECML.cp_upper_q103_L0`, `QECML.cp_upper_q103_L1_R0`,
  `QECML.cp_upper_q103_L2`, `QECML.cp_upper_q103_R1`, `QECML.cp_upper_q103_R2`, `QECML.cp_upper_q103_bulk`,
  `QECML.obs_accept_q103`, `QECML.obs_cp_q103`, `QECML.obs_first_q103`, `QECML.pMLPlanar_exp_decay_of_conclQ103`,
  `QECML.pMLPlanar_exp_decay_subexp_q103`, `QECML.pMLPlanar_tendsto_zero_of_conclQ103`,
  `QECML.pMLPlanar_tendsto_zero_poly_q103`, `QECML.pMLPlanar_tendsto_zero_subexp_q103`,
  `QECML.theoremB_certified_q103`, `QECML.theoremB_certified_q103_obs`, `QECML.theoremB_certified_q103_seq`,
  `QECML.theoremB_certified_q103_three`, `QECML.theoremB_q103_main`, `QECML.thresholdConclQ103_of_theoremQ103Concl`,
  `QECML.threshold_q103_certified`, `QECML.threshold_q103_certified_obs`, `QECML.threshold_q103_certified_three`,
  `QECML.threshold_q103_general_certified_seq` and `QECML.threshold_q103_main`.
- Listed theorems that the statements of both the p = 0.102 certificate (paper version 4.0) and the p = 0.103
  certificate (paper version 5.0) depend on: `QECML.S3Fam.theoremA_of_hypsK` and `QECML.S3Fam.theoremB_of_hypsK`.

Group B:

- Statements at p = 0.104 that assume the single level 3.54e-4 for every type, a hypothesis not tested by any
  certificate run; they therefore support no result of the paper: `QECML.theoremB_q104_T354`,
  `QECML.threshold_q104_T354`, `QECML.S3Fam.theoremB_T354` and `QECML.S3Fam.threshold_T354`.
- Other theorems of the chains at p = 0.100, 0.102 and 0.103 (the stage forms of the chain at 0.100, confidence lemmas
  that no certificate statement uses, and a form of the certificate at 0.102 that the README of version 4.0 does not
  name): `QECML.S3Fam.certified_seqK`, `QECML.S3Fam.theoremB_a12_routes`, `QECML.S3Fam.theoremB_every_a1`,
  `QECML.S3Fam.theoremB_v2`, `QECML.cert_confidence_B`, `QECML.cert_confidence_seq`, `QECML.cert_confidence_seq_unif`,
  `QECML.theoremB_a12`, `QECML.theoremB_a12_T2`, `QECML.theoremB_a12_T2ev`, `QECML.theoremB_a12_count`,
  `QECML.theoremB_a12_countB`, `QECML.theoremB_a12_cov`, `QECML.theoremB_a12_final`, `QECML.theoremB_a12_split`,
  `QECML.theoremB_v1_1`, `QECML.threshold_a12`, `QECML.threshold_a12_T2`, `QECML.threshold_a12_countB`,
  `QECML.threshold_a12_cov`, `QECML.threshold_a12_final` and `QECML.threshold_certified_q102`.
- Forms of the certified statements at p = 0.104 that split the level over the looks, namely the per-look split of the
  registered design and the general sequential forms (with a sample size for each look, or for each type and look),
  together with their lemmas. The registered per-type union form does not use them:
  `QECML.theoremB_certified_q104_TE_perlook`, `QECML.threshold_q104_TE_certified_perlook`,
  `QECML.theoremB_certified_q104_TE_seq`, `QECML.threshold_q104_TE_general_certified_seq`,
  `QECML.theoremB_certified_q104_TE_seqN`, `QECML.threshold_q104_TE_general_certified_seqN`,
  `QECML.S3Fam.certified_seqKCol_iut`, `QECML.S3Fam.certified_seqKCol_iutN`, `QECML.cert_confidence_seq_iut_typed` and
  `QECML.cert_confidence_seq_iut_typedN`.
- The general width statement at p = 0.105 in the union form with activity flags; the registered width statements do
  not use it: `QECML.threshold_q105_M3c_width_general_certified_useq`.
- The special cases for polynomial widths at p = 0.104 and p = 0.105; no result of the paper uses them:
  `QECML.pMLPlanar_tendsto_zero_poly_q104_TE` and `QECML.pMLPlanar_tendsto_zero_poly_q105_M3c`.

`scripts/ClosureT10.lean` computes the list in Groups A and B from the dependencies in the compiled library. After the
build, run it from the project root with `lake env lean scripts/ClosureT10.lean`. The script's roots are the 126 names
in `scripts/unused/table10_plus.txt`: the Lean names of Table 10, with its families written out, and those of Lemma 2.9
and Proposition 2.10 (listed in `plus.txt`). `extract_table10.py` makes `table10_plus.txt` from the paper source and
`plus.txt`. Of these roots, 100 are in this release, 20 in `lean_counting` and 6 only in `lean_d1`; 4 of the 100, the
count statements of the certificate under measurement errors, are also in `lean_d1`. `scripts/ClosureT10.lean` also
reads `rootsA.txt` and `pattern.txt`. Its output on this release is `scripts/unused/ClosureT10.out`; `listed.txt` holds
the list with its groups, and `unreachable.txt` every constant of the library outside the dependencies of the roots.

## Names in the sources

- Theorem B is the bound on the optimal failure probability; the 2D lemma is the failure bound of the auxiliary
  decoder (the paper's Theorem 5.3), with its T1 and T2 terms. Lemmas A, B, C, X and (W0, W1, R) are the steps of the
  proof outlined in the paper and written out in its Appendix A.
- S3 and S3' denote the auxiliary (windowed) decoder; its stage 1 is the registered program. `S3Prog.V6` and
  `S3Fam.Hcov` are conditions (V6) and (Hcov).
- Type-dependent levels: every counted block pays the level of its own block column, κ_e ε_b in the three block
  columns at each side of the code and ε_b in the bulk (`QECML/TwoD/T2Col.lean`); `S3Fam.HstatKCol` is the
  corresponding statistical input. Names with `Col` belong to this construction at any κ_e. `TE` marks its instance at
  κ_e = 3 (the certificate at 0.104), and `ST`, `M3c`, `q105` or `Q105` mark its stacked form on the tracked T2 bound
  at the level set M3c (the certificate at 0.105). `QECML/TwoD/STk/` holds the level tables of the stacked form and
  their kernel checks.
- Names that contain `E329`, `q103` or `Q103` belong to the certificate at 0.103; `K2`, `q102` or `Q102`, to the one
  at 0.102; and `T354`, to an intermediate bound at 3.54e-4 with the tracked family bound. With window radius
  L ≤ R < 1.5 L there are seven column types (`L0`, `L1`, `L2`, bulk, `R2`, `R1`, `R0`), the reference code has
  7 × 7 blocks, and the first three and the last three block rows are declared bad.
- Square codes in the sources have `W = H` and distance `H + 1`, that is w = d - 1; the paper's square codes have
  w = d.
- Docstrings cite no theorem numbers. Besides the names above, the docstrings use Theorem A for the failure bound of
  the auxiliary decoder at the certified value of p, Theorem Q102 and Theorem Q103 for the bounds of the certificates
  at 0.102 and 0.103, and Proposition M for the paper's Proposition 2.10.
