import QECML.TwoD.HeadlineK2
import QECML.TwoD.HeadlineMain
import QECML.CPQ102

/-!
# Theorem Q102: optimal decoding at q = 0.102

The statement of the registered q = 0.102 certificate. The registered stage-1 program has block side `L` and window
radius `R`
with `D = 4 + ⌊2R/L⌋ = 6` (registered: `L = 280`, `R = 419 = 1.5 L - 1`; `D_eq_six_reg`). There are seven column
types `L0, L1, L2, bulk, R2, R1, R0`; the reference code has `7 × 7` blocks, with the reference block of type `t` at
column `t`, row `3`. Block rows `0-2` and `n_y-3 .. n_y-1` are fiat.

* `theoremB_q102_main`: V6, `Hcov`, `D = 6`, `L ≥ 2` and `HstatK 2 0.102 3e-4` give, for every `q ≤ 0.102`, `W ≥ 1`
  and `H ≥ 41 L`: `P_ML,q(fail; W, H) ≤ 35 n_x e^{-0.1 (n_y - 40)} + 2.5·10⁴ n_x e^{-0.02 (n_y - 40)}` with
  `n_x = max(6, ⌈W/L⌉)` and `n_y = ⌊H/L⌋` (the registration's `w = W`, `d = H + 1`). The later stages use a
  minimum-weight solver with unit weights, as in `theoremB_a12_main`.
* `threshold_q102_main`: under the same hypotheses the ML failure probability of the square planar codes tends to `0`
  at every `q ∈ [0, 0.102]`.
* `theoremB_certified_q102`, `threshold_certified_q102`: under the binomial model of the certificate's counts
  (`n = 2·10⁵` per type, binomial with the true reference rates `refRateQ102`), either the conclusion holds or the
  certificate accepts (every type at most `17` bad blocks) with probability at most `10⁻⁹`.
-/

open Filter Topology Finset Classical

namespace QECML

/-- The registered block side and window radius give `D = 6`. -/
theorem D_eq_six_reg : 4 + 2 * 419 / 280 = 6 := by norm_num

/-- **Theorem Q102 for the registered stage-1 program.** If the stage-1 program is syndrome-only (V6) and translation
covariant across code sizes (`Hcov`), `D = 4 + ⌊2R/L⌋ = 6` and `L ≥ 2`, and the seven reference blocks have bad
probability at most `3e-4` at `q = 0.102` (`HstatK 2`), then for every `q ≤ 0.102`, `W ≥ 1`, `H ≥ 41 L`:
`P_ML,q(fail; W, H) ≤ 35 n_x e^{-0.1 (n_y - 40)} + 2.5·10⁴ n_x e^{-0.02 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
`n_y = ⌊H/L⌋`. -/
theorem theoremB_q102_main (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4)
    {q : ℝ} (hq : q ≤ 0.102) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      35 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        2.5e4 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.02 * ((nyOf sp.L H : ℝ) - 40)) :=
  (sp.toFam hV6).theoremB_K2 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq hW hH

/-- **Threshold ≥ 0.102 for the registered stage-1 program**: under the hypotheses of `theoremB_q102_main`, for every
`q ∈ [0, 0.102]` the ML failure probability of the square planar code of side `H` tends to `0` as `H → ∞`. -/
theorem threshold_q102_main (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.102) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  (sp.toFam hV6).threshold_K2 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq0 hq

/-- The conclusion of Theorem Q102 for a block side `L`. -/
def TheoremQ102Concl (L : ℕ) : Prop :=
  ∀ (q : ℝ), q ≤ 0.102 → ∀ (W H : ℕ), 1 ≤ W → 41 * L ≤ H →
    pMLPlanar (W - 1) (H - 1) q ≤
      35 * (nxOfN 6 L W : ℝ) * Real.exp (-0.1 * ((nyOf L H : ℝ) - 40)) +
        2.5e4 * (nxOfN 6 L W : ℝ) * Real.exp (-0.02 * ((nyOf L H : ℝ) - 40))

/-- The true bad probability at `q = 0.102` of the reference block of type `t`: column `t`, row `3` of the
`7 × 7`-block reference code, with `t = 0, …, 6` for `L0, L1, L2, bulk, R2, R1, R0`. -/
noncomputable def refRateQ102 (sp : S3Prog) (hV6 : sp.V6) (t : Fin 7) : ℝ :=
  prob (bernProd 0.102) (fun E => ((sp.toFam hV6).refStage1K 2).bad E ((sp.toFam hV6).refBlockK 2 t))

theorem refRateQ102_le_one (sp : S3Prog) (hV6 : sp.V6) (t : Fin 7) : refRateQ102 sp hV6 t ≤ 1 := by
  unfold refRateQ102 prob
  calc (∑ E, if ((sp.toFam hV6).refStage1K 2).bad E ((sp.toFam hV6).refBlockK 2 t) then bernProd 0.102 E else 0)
      ≤ ∑ E, bernProd 0.102 E := Finset.sum_le_sum fun E _ => by
        split_ifs
        · exact le_rfl
        · exact bernProd_nonneg (by norm_num) (by norm_num) E
    _ = 1 := sum_bernProd _

/-- Without `HstatK 2 0.102 3e-4`, some reference rate exceeds `3e-4`. -/
theorem exists_rate_gt_q102 (sp : S3Prog) (hV6 : sp.V6) (h : ¬ (sp.toFam hV6).HstatK 2 0.102 3e-4) :
    ∃ t, 3e-4 < refRateQ102 sp hV6 t := by
  unfold S3Fam.HstatK at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, ht⟩

/-- **Theorem Q102, certified.** Under the binomial model of the certificate's counts (`n = 2·10⁵` per type, with the
true reference rates): either the conclusion of Theorem Q102 holds, or the certificate accepts (every type has at most
`17` bad blocks) with probability at most `10⁻⁹`. -/
theorem theoremB_certified_q102 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (K : Fin 7 → Ω → ℕ)
    (hlaw : ∀ t j, (∑ ω, if K t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp hV6 t ^ j * (1 - refRateQ102 sp hV6 t) ^ (200000 - j)) :
    TheoremQ102Concl sp.L ∨ (∑ ω, if (∀ t, K t ω ≤ 17) then P ω else 0) ≤ 1e-9 := by
  by_cases hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4
  · exact Or.inl fun q hq W H hW hH => theoremB_q102_main sp hV6 hD hL2 hcov hstat hq hW hH
  · refine Or.inr ?_
    obtain ⟨t0, ht0⟩ := exists_rate_gt_q102 sp hV6 hstat
    have h := cert_confidence_q102 (T := Fin 7) (by simp) P hP K (refRateQ102 sp hV6) (refRateQ102_le_one sp hV6)
      hlaw
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, K t ω ≤ 17
    · rw [ite_eq_left hacc, ite_eq_left ⟨hacc, t0, ht0⟩]
    · rw [ite_eq_right hacc, ite_eq_right fun h' => hacc h'.1]

/-- **Threshold ≥ 0.102, certified.** Under the binomial model of the certificate's counts: either the ML failure
probability of the square planar codes tends to `0` at every `q ∈ [0, 0.102]`, or the certificate accepts with
probability at most `10⁻⁹`. -/
theorem threshold_certified_q102 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (K : Fin 7 → Ω → ℕ)
    (hlaw : ∀ t j, (∑ ω, if K t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp hV6 t ^ j * (1 - refRateQ102 sp hV6 t) ^ (200000 - j)) :
    (∀ q : ℝ, 0 ≤ q → q ≤ 0.102 → Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0)) ∨
      (∑ ω, if (∀ t, K t ω ≤ 17) then P ω else 0) ≤ 1e-9 := by
  by_cases hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4
  · exact Or.inl fun q hq0 hq => threshold_q102_main sp hV6 hD hL2 hcov hstat hq0 hq
  · refine Or.inr ?_
    obtain ⟨t0, ht0⟩ := exists_rate_gt_q102 sp hV6 hstat
    have h := cert_confidence_q102 (T := Fin 7) (by simp) P hP K (refRateQ102 sp hV6) (refRateQ102_le_one sp hV6)
      hlaw
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, K t ω ≤ 17
    · rw [ite_eq_left hacc, ite_eq_left ⟨hacc, t0, ht0⟩]
    · rw [ite_eq_right hacc, ite_eq_right fun h' => hacc h'.1]

end QECML
