# QECML: Lean proofs for the optimal threshold of the planar surface code

This Lean 4 project contains the formal proofs for the paper "Certified lower bounds on the optimal-decoding threshold
of the surface code", version 4.0. For the planar surface code with independent bit flips (one error sector), it
bounds the failure probability of maximum-likelihood decoding and shows that the optimal threshold is at least 0.102
(the paper's Theorem 2.5), under conditions (V6), (Hcov) and (Bin) of the paper, with confidence
1 - 1e-9. Lean checks the bound only at the registered parameters: bad-block level 3e-4, level parameter a1 = 16 and
window radius L ≤ R < 1.5 L (registered: R = 1.5 L - 1). The project also keeps the proofs for the earlier
certificate, threshold at least 0.100 with confidence 1 - 2e-9 (bad-block level 5e-4, a1 = 12, R = L - 1), which
versions 2 and 3 of the paper state and version 4.0 supersedes. The argument that the rounding of the sampler's flip
probabilities does not change the confidence is proved in the paper and not in Lean: in version 4.0 for the
certificate at 0.102, and in versions 2 and 3 for the earlier one.

## Build

Requirements: elan (the Lean toolchain manager). From the project root:

    bash scripts/build.sh

This downloads the prebuilt Mathlib, builds the library and prints the axioms of the main theorems, each of which
depends on `propext`, `Classical.choice` and `Quot.sound` at most. Lean version: 4.35.0-rc3 (`lean-toolchain`);
Mathlib: commit c55e6e786f49 (`lake-manifest.json`). The library has 83 modules under `QECML/`. It contains no
`sorry`, no `axiom` declaration and no `native_decide`.

## Main theorems

The certificate at p = 0.102 (Theorem 2.5 of version 4.0):

- `QECML.theoremB_q102_main`, `QECML.threshold_q102_main` (`QECML/TwoD/HeadlineQ102.lean`): the bound
  `35 n_x e^{-0.1 (n_y - 40)} + 2.5e4 n_x e^{-0.02 (n_y - 40)}`, with `n_x = max(6, ⌈w/L⌉)`, for every width and every
  distance `d ≥ 41 L + 1`, and the threshold along the codes with w = d - 1, from (V6), (Hcov), `⌊2R/L⌋ = 2`,
  `L ≥ 2`, and the bound 3e-4 on the seven bad-block probabilities at `p = 0.102` (`S3Fam.HstatK 2`).
- `QECML.pMLPlanar_tendsto_zero_subexp_q102`, `QECML.pMLPlanar_exp_decay_subexp_q102` and
  `QECML.pMLPlanar_tendsto_zero_poly_q102` (`QECML/TwoD/ThresholdWidthQ102.lean`): the threshold at 0.102 along every
  width that grows subexponentially in the distance, polynomial widths included. Under the same hypotheses, the
  failure probability at every `p ≤ 0.102` tends to 0 and is eventually at most `e^{-H/(100 L)}`, where `H + 1` is the
  distance.
- `QECML.theoremB_certified_q102` (`QECML/TwoD/HeadlineQ102.lean`), `QECML.threshold_q102_general_certified` and
  the family-wise forms (`QECML/TwoD/ThresholdWidthQ102.lean`): the confidence statements. The binomial model of the
  counts, condition (Bin), is the hypothesis `hlaw`; no bound on the bad-block probabilities is assumed.
  `QECML.cert_confidence_q102` (`QECML/CPQ102.lean`) is the Bonferroni bound over the seven types.
- `QECML.obs_accept_q102`, `QECML.obs_cp_q102`, `QECML.cp_upper_q102_k*`, `QECML.cp_tight_q102_k*`
  (`QECML/TwoD/CertObservedQ102.lean`): the accepted counts satisfy the acceptance rule, and the quoted
  Clopper–Pearson upper bounds are valid and correctly rounded up.
- `QECML.S3Fam.h2d_K2` (`QECML/TwoD/HeadlineK2.lean`): the failure bound of the auxiliary decoder (the paper's
  Theorem 5.3) at the registered parameters, with the constants above. `QECML/S3/TypesK.lean` and
  `QECML/S3/TypeFromCovK.lean` give the block types for every window radius.

The earlier certificate at p = 0.100 (versions 2 and 3 of the paper):

- `QECML.theoremB_a12_main`, `QECML.threshold_a12_main` (`QECML/TwoD/HeadlineMain.lean`): the bound on the optimal
  failure probability for every width and distance, and the threshold along the codes with w = d - 1, from (V6)
  (`S3Prog.V6`), (Hcov) (`S3Fam.Hcov`), `R = L - 1`, `L ≥ 2`, and the bound 5e-4 on the five bad-block probabilities
  at `p = 0.100` (`S3Fam.Hstat`).
- `QECML.pMLPlanar_tendsto_zero_subexp`, `QECML.pMLPlanar_exp_decay_subexp` and `QECML.pMLPlanar_tendsto_zero_poly`
  (`QECML/TwoD/ThresholdWidth.lean`): the threshold at 0.100 along every subexponentially growing width, with the same
  rate.
- `QECML.theoremB_certified`, `QECML.theoremB_certified_familywise` (`QECML/TwoD/HeadlineCert.lean`),
  `QECML.threshold_a12_general_certified` and `QECML.threshold_a12_general_familywise`
  (`QECML/TwoD/ThresholdWidth.lean`): its confidence statements.
- `QECML.obs_accept`, `QECML.obs_cp`, `QECML.cp_upper_k*`, `QECML.cp_tight_k*` (`QECML/TwoD/CertObserved.lean`): its
  accepted counts and quoted Clopper–Pearson upper bounds.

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
  proves it at the registered parameters of each certificate: with the constants `35`, `0.1`, `2.5e4`, `0.02` for the
  certificate at 0.102 (`QECML/TwoD/HeadlineK2.lean`), and with `2e4`, `0.02` in the second term for the earlier one
  (`QECML/TwoD/HeadlineFull.lean`).
- Lemmas A, B, C, X and (W0, W1, R) are the steps (A), (B), (C), (X) and (W) of the proof outlined in the paper and
  written out in its Appendix A.
- `S3Prog.V6` and `S3Fam.Hcov` are conditions (V6) and (Hcov); the paper's validations V2, V4 and V6 test them.
- The acceptance rule of the certificate at 0.102: `n = 2e5` samples per type, accept iff at most 17 are bad. Design A
  is the earlier certificate's rule: `n = 1.2e5` samples per type, accept iff at most 18 are bad.
- Names with the suffix `K2`, `q102` or `Q102` belong to the certificate at 0.102. Its window radius satisfies
  L ≤ R < 1.5 L, so a block's bad event reads the errors up to two block columns beyond its neighbours: there are
  seven column types (`L0`, `L1`, `L2`, bulk, `R2`, `R1`, `R0`), the reference code has 7 × 7 blocks, and the first
  and last three block rows are declared bad.
- Square codes in the sources have `W = H` and distance `H + 1`, that is w = d - 1; the paper's square codes have
  w = d.
