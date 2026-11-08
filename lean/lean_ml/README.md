# QECML: Lean proofs for the optimal threshold of the planar surface code

This Lean 4 project contains the formal proofs for the paper "Certified lower bounds on the optimal-decoding threshold
of the surface code", version 5.0. For the planar surface code with independent bit flips (one error sector), it bounds
the failure probability of maximum-likelihood decoding and shows that the optimal threshold is at least 0.103 (the
paper's Theorem 2.5), under conditions (V6), (Hcov) and (Bin) of the paper, with confidence 1 - 1e-9. Lean checks the
bound only at the registered parameters: bad-block level 3.29e-4, level parameter a1 = 16 and window radius L ≤ R <
1.5 L (registered: L = 352, R = 527). The project also keeps the proofs for the earlier certificates: threshold at least
0.102 with confidence 1 - 1e-9 (bad-block level 3e-4, a1 = 16), which version 4.0 of the paper states as its
Theorem 2.5, and threshold at least 0.100 with confidence 1 - 2e-9 (bad-block level 5e-4, a1 = 12, R = L - 1), which
versions 2 and 3 state. Version 5.0 supersedes both. The argument that the rounding of the sampler's flip probabilities
does not change the confidence is proved in the paper and not in Lean, in each version for its own certificate.

## Build

Requirements: elan (the Lean toolchain manager). From the project root:

    bash scripts/build.sh

This downloads the prebuilt Mathlib, builds the library and prints the axioms of the main theorems, each of which
depends on `propext`, `Classical.choice` and `Quot.sound` at most. Lean version: 4.35.0-rc3 (`lean-toolchain`);
Mathlib: commit c55e6e786f49 (`lake-manifest.json`). The library has 100 modules under `QECML/`. It contains no
`sorry`, no `axiom` declaration and no `native_decide`.

## Main theorems

The certificate at p = 0.103 (Theorem 2.5 of version 5.0):

- `QECML.theoremB_q103_main`, `QECML.threshold_q103_main` (`QECML/TwoD/HeadlineQ103.lean`): the bound
  `36 n_x e^{-0.1 (n_y - 40)} + 3.8e4 n_x e^{-0.015 (n_y - 40)}`, with `n_x = max(6, ⌈w/L⌉)`, for every width and
  every distance `d ≥ 41 L + 1`, and the threshold along the codes with w = d - 1, from (V6), (Hcov),
  `⌊2R/L⌋ = 2`, `L ≥ 2`, and the bound 3.29e-4 on the seven bad-block probabilities at `p = 0.103`
  (`S3Fam.HstatK 2`).
- `QECML.pMLPlanar_tendsto_zero_subexp_q103`, `QECML.pMLPlanar_exp_decay_subexp_q103` and
  `QECML.pMLPlanar_tendsto_zero_poly_q103` (`QECML/TwoD/ThresholdWidthQ103.lean`): the threshold at 0.103 along every
  width that grows subexponentially in the distance, polynomial widths included. Under the same hypotheses, the
  failure probability at every `p ≤ 0.103` tends to 0 and is eventually at most `e^{-H/(200 L)}`, where `H + 1` is
  the distance.
- `QECML.theoremB_certified_q103`, `QECML.threshold_q103_certified` (`QECML/TwoD/CertQ103.lean`): the confidence
  statements (Section 2.4 of the paper) for the registered sequential design. Each type is sampled in up to three looks
  of 125,040, 187,560 and 250,080 samples, with cutoffs 7, 19 and 32 at level 1e-9 / 3 per look, and is accepted at the
  first look whose count is at most the cutoff. The binomial model of the counts, condition (Bin), is the hypothesis
  `hlaw`; no bound on the bad-block probabilities is assumed. Either the theorem's conclusion holds, or the probability
  that the design accepts every type is at most 1e-9 (intersection-union: each type is tested at the full level). The
  general forms are `QECML.theoremB_certified_q103_seq` and `QECML.threshold_q103_general_certified_seq`; the
  probability argument is `QECML.cert_confidence_seq_iut` (`QECML/CPSeq.lean`) and `QECML.S3Fam.certified_seqK_iut`
  (`QECML/S3/CertSeqK.lean`); `QECML.cp_q103` (`QECML/TwoD/CertQ103.lean`) checks the three looks with the per-look
  checks of `QECML/CPQ103.lean`, which also shows that each cutoff is the largest count that passes its look.
- `QECML.obs_accept_q103`, `QECML.obs_first_q103`, `QECML.obs_cp_q103`, `QECML.theoremB_certified_q103_obs`,
  `QECML.threshold_q103_certified_obs`, `QECML.cp_upper_q103_*` and `QECML.cp_tight_q103_*`
  (`QECML/TwoD/CertObservedQ103.lean`): the accepted counts (Table 6 of the paper). Each type was accepted at the first
  look whose count was at most that look's cutoff. With these counts, the certified statements say that either the
  theorem's conclusion holds, or the observed outcome lies in the acceptance event and that event has probability at
  most 1e-9. The quoted Clopper-Pearson upper bounds are valid and correctly rounded up.
- `QECML.S3Fam.h2d_E329` (`QECML/TwoD/HeadlineE329.lean`): the failure bound of the auxiliary decoder (the paper's
  Theorem 5.3) at these parameters, with the constants above.

The certificate at p = 0.102 (Theorem 2.5 of version 4.0 of the paper; these modules are unchanged):

- `QECML.theoremB_q102_main`, `QECML.threshold_q102_main` (`QECML/TwoD/HeadlineQ102.lean`): the bound
  `35 n_x e^{-0.1 (n_y - 40)} + 2.5e4 n_x e^{-0.02 (n_y - 40)}` and the threshold, from the bound 3e-4 on the seven
  bad-block probabilities at `p = 0.102`; `QECML/TwoD/ThresholdWidthQ102.lean` gives the threshold along
  subexponential widths.
- `QECML.theoremB_certified_q102` (`QECML/TwoD/HeadlineQ102.lean`), `QECML.threshold_q102_general_certified` and
  the family-wise forms (`QECML/TwoD/ThresholdWidthQ102.lean`): its confidence statements, with
  `QECML.cert_confidence_q102` (`QECML/CPQ102.lean`).
- `QECML.obs_accept_q102`, `QECML.obs_cp_q102`, `QECML.cp_upper_q102_k*`, `QECML.cp_tight_q102_k*`
  (`QECML/TwoD/CertObservedQ102.lean`): its accepted counts and quoted Clopper-Pearson upper bounds.
- `QECML.S3Fam.h2d_K2` (`QECML/TwoD/HeadlineK2.lean`): the failure bound of the auxiliary decoder at its parameters.
  `QECML/S3/TypesK.lean` and `QECML/S3/TypeFromCovK.lean` give the block types for every window radius.

The earlier certificate at p = 0.100 (versions 2 and 3 of the paper):

- `QECML.theoremB_a12_main`, `QECML.threshold_a12_main` (`QECML/TwoD/HeadlineMain.lean`): the bound on the optimal
  failure probability for every width and distance, and the threshold along the codes with w = d - 1, from (V6)
  (`S3Prog.V6`), (Hcov) (`S3Fam.Hcov`), `R = L - 1`, `L ≥ 2`, and the bound 5e-4 on the five bad-block probabilities
  at `p = 0.100` (`S3Fam.Hstat`).
- `QECML.pMLPlanar_tendsto_zero_subexp`, `QECML.pMLPlanar_exp_decay_subexp` and `QECML.pMLPlanar_tendsto_zero_poly`
  (`QECML/TwoD/ThresholdWidth.lean`): the threshold at 0.100 along every subexponentially growing width.
- `QECML.theoremB_certified`, `QECML.theoremB_certified_familywise` (`QECML/TwoD/HeadlineCert.lean`),
  `QECML.threshold_a12_general_certified` and `QECML.threshold_a12_general_familywise`
  (`QECML/TwoD/ThresholdWidth.lean`): its confidence statements.
- `QECML.obs_accept`, `QECML.obs_cp`, `QECML.cp_upper_k*`, `QECML.cp_tight_k*` (`QECML/TwoD/CertObserved.lean`): its
  accepted counts and quoted Clopper-Pearson upper bounds.

The certificate under measurement errors:

- `QECML.d1_accept`, `QECML.d1_cp`, `QECML.d1_cp_upper_k4` and related lemmas (`QECML/D1Observed.lean`): the counts of
  the certificate under measurement errors. The paper's certified-threshold theorem under measurement errors, which
  rests on that certificate, is proved in the separate development `lean_d1` (namespace `QECD1`), which checks the
  same counts.

`scripts/Axioms.lean` lists these theorems and the lemmas they rest on.

## Names in the sources

- Theorem B is the bound on the optimal failure probability. Theorem A, a named hypothesis in early modules, is the
  failure bound of the auxiliary decoder.
- S3 and S3' denote the auxiliary (windowed) decoder; its stage 1 is the registered program.
- The 2D lemma is the failure bound of the auxiliary decoder (the paper's Theorem 5.3), with its T1 and T2 terms. Lean
  proves it at the registered parameters of each certificate: with the constants `36`, `0.1`, `3.8e4`, `0.015` for the
  certificate at 0.103 (`QECML/TwoD/HeadlineE329.lean`), `35`, `0.1`, `2.5e4`, `0.02` for the one at 0.102
  (`QECML/TwoD/HeadlineK2.lean`), and `2e4`, `0.02` in the second term for the earliest one
  (`QECML/TwoD/HeadlineFull.lean`).
- Lemmas A, B, C, X and (W0, W1, R) are the steps (A), (B), (C), (X) and (W) of the proof outlined in the paper and
  written out in its Appendix A.
- `S3Prog.V6` and `S3Fam.Hcov` are conditions (V6) and (Hcov); the paper's validations V2, V4 and V6 test them.
- The acceptance rules: at 0.103, the three looks above (`looksQ103`, `cutsQ103`); at 0.102, `n = 2e5` samples per
  type, accept iff at most 17 are bad; design A, the rule at 0.100: `n = 1.2e5` samples per type, accept iff at most
  18 are bad.
- Names with the suffix `E329`, `q103` or `Q103` belong to the certificate at 0.103, and names with the suffix `K2`,
  `q102` or `Q102` to the one at 0.102. Both have window radius L ≤ R < 1.5 L, so a block's bad event reads the errors
  up to two block columns beyond its neighbours: there are seven column types (`L0`, `L1`, `L2`, bulk, `R2`, `R1`,
  `R0`), the reference code has 7 × 7 blocks, and the first and last three block rows are declared bad.
- Square codes in the sources have `W = H` and distance `H + 1`, that is w = d - 1; the paper's square codes have
  w = d.
