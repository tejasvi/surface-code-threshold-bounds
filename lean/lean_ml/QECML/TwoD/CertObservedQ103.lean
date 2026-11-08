import QECML.TwoD.CertQ103
import QECML.TwoD.CertObserved

/-!
# The accepted q = 0.103 certificate: the observed counts at the accepting looks

The registered analysis of the run (L = 352, R = 527, looks `looksQ103`, cutoffs `cutsQ103`, `ε* = 3.29e-4`,
`10⁻⁹ / 3` per look) accepted the certificate, every type at its first look with a count at most the cutoff. In the
indexing of the
reference blocks (`refColK 2`: 0 = L0, 1 = L1, 2 = L2, 3 = bulk, 4 = R2, 5 = R1, 6 = R0) the accepting looks are
`obsLookQ103` (0-based), the counts there `obsKQ103`, and the counts at the first look `obsK1Q103`, read from the
analysis output by a script.

* `obs_accept_q103`: each type's count at its accepting look is at most that look's cutoff (kernel evaluation).
* `obs_first_q103`: the accepting look is the first look with a count at most the cutoff (the types accepted at look 2
  have counts above `cutsQ103 0` at look 1).
* `obs_cp_q103`: for every type, `F(k_t; n_t, 3.29e-4) ≤ 10⁻⁹ / 3` at its accepting look.
* `obs_in_accept_q103`: an outcome with these counts at the accepting looks lies in the acceptance event
  `∀ t, ∃ j, K t j ≤ cutsQ103 j` of `theoremB_certified_q103`.
* `theoremB_certified_q103_obs`, `threshold_q103_certified_obs`: the certified statements instantiated with the
  observed counts: the conclusion holds, or the observed outcome lies in an acceptance event of probability at most
  `10⁻⁹`.
* `cp_upper_q103_*`, `cp_tight_q103_*`: the exact one-sided Clopper–Pearson upper bounds at level `10⁻⁹ / 3` of the
  observed pairs, quoted rounded up to four digits.
-/

open Finset

namespace QECML

/-- The accepting look of each type (0-based), indexed by reference column (`L0, L1, L2, bulk, R2, R1, R0`). -/
def obsLookQ103 : Fin 7 → Fin 3 := ![0, 0, 1, 0, 0, 1, 0]

/-- The observed bad-block counts at each type's accepting look. -/
def obsKQ103 : Fin 7 → ℕ := ![2, 4, 10, 7, 3, 12, 4]

/-- The observed bad-block counts at the first look. -/
def obsK1Q103 : Fin 7 → ℕ := ![2, 4, 9, 7, 3, 10, 4]

/-- **The observed counts pass the registered cutoffs**: each type's count at its accepting look is at most that
look's cutoff. -/
theorem obs_accept_q103 : ∀ t, obsKQ103 t ≤ cutsQ103 (obsLookQ103 t) := by decide

/-- **The registered sequential rule**: a type accepted at the first look has the same count there; a type accepted
later has a count above the first cutoff at the first look. -/
theorem obs_first_q103 : ∀ t, (obsLookQ103 t = 0 → obsKQ103 t = obsK1Q103 t) ∧
    (obsLookQ103 t ≠ 0 → cutsQ103 0 < obsK1Q103 t) := by decide

/-- **Each type's Clopper–Pearson condition at its accepting look**: `F(k_t; n_t, 3.29e-4) ≤ 10⁻⁹ / 3`. -/
theorem obs_cp_q103 : ∀ t, binomCDF (looksQ103 (obsLookQ103 t)) (obsKQ103 t) 3.29e-4 ≤ 1e-9 / 3 := fun t =>
  (binomCDF_mono_k (obs_accept_q103 t) (by norm_num) (by norm_num)).trans (cp_q103 _)

/-- An outcome whose counts at the accepting looks are the observed ones lies in the acceptance event. -/
theorem obs_in_accept_q103 {Ω : Type*} (Kc : Fin 7 → Fin 3 → Ω → ℕ) (ω₀ : Ω)
    (hobs : ∀ t, Kc t (obsLookQ103 t) ω₀ = obsKQ103 t) : ∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ103 j := fun t =>
  ⟨obsLookQ103 t, (hobs t).symm ▸ obs_accept_q103 t⟩

/-- **The bound at q = 0.103, certified, instantiated with the observed counts**: under the binomial model of the
counts at the registered looks, for an outcome `ω₀` with the observed counts at the accepting looks, either the
conclusion of `theoremB_q103_main` holds, or `ω₀` lies in the acceptance event and that event has probability at
most `10⁻⁹`. -/
theorem theoremB_certified_q103_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ103 j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (looksQ103 j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ103 t) ω₀ = obsKQ103 t) :
    TheoremQ103Concl sp.L ∨ ((∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ103 j) ∧
      (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ103 j) then P ω else 0) ≤ 1e-9) := by
  rcases theoremB_certified_q103 sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q103 Kc ω₀ hobs, h⟩

/-- **The threshold at q = 0.103, certified, instantiated with the observed counts**: with the hypotheses of
`theoremB_certified_q103_obs`, either `ThresholdConclQ103 L` holds, or `ω₀` lies in the acceptance event and that
event has probability at most `10⁻⁹`. -/
theorem threshold_q103_certified_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ103 j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (looksQ103 j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ103 t) ω₀ = obsKQ103 t) :
    ThresholdConclQ103 sp.L ∨ ((∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ103 j) ∧
      (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ103 j) then P ω else 0) ≤ 1e-9) := by
  rcases threshold_q103_certified sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q103 Kc ω₀ hobs, h⟩

/-! ## The quoted Clopper–Pearson upper bounds

For each observed pair `(n, k)` at an accepting look, the exact one-sided upper bound `p_U` at level `10⁻⁹ / 3` (the
root of `F(k; n, p) = 10⁻⁹ / 3`) is quoted rounded up to four digits. Since `F(k; n, ·)` is antitone on `[0, 1]`,
`F(k; n, u) ≤ 10⁻⁹ / 3` gives `p_U ≤ u`, and `10⁻⁹ / 3 < F(k; n, u - 10⁻⁷)` gives `p_U > u - 10⁻⁷`: the quoted values
are the correctly rounded-up bounds. Kernel evaluations (`decide +kernel`). -/

/-- Types L0: `p_U(k = 2, n = 125040) ≤ 2.228e-04`. -/
theorem cp_upper_q103_L0 : binomCDF 125040 2 (2228 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 125040) (k := 2) (a := 2228) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_L0 : 1 / 3000000000 < binomCDF 125040 2 (2227 / 10000000) := by
  have h := cpCheckGt_sound (n := 125040) (k := 2) (a := 2227) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types L1, R0: `p_U(k = 4, n = 125040) ≤ 2.617e-04`. -/
theorem cp_upper_q103_L1_R0 : binomCDF 125040 4 (2617 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 125040) (k := 4) (a := 2617) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_L1_R0 : 1 / 3000000000 < binomCDF 125040 4 (2616 / 10000000) := by
  have h := cpCheckGt_sound (n := 125040) (k := 4) (a := 2616) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types L2: `p_U(k = 10, n = 187560) ≤ 2.401e-04`. -/
theorem cp_upper_q103_L2 : binomCDF 187560 10 (2401 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 187560) (k := 10) (a := 2401) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_L2 : 1 / 3000000000 < binomCDF 187560 10 (2400 / 10000000) := by
  have h := cpCheckGt_sound (n := 187560) (k := 10) (a := 2400) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types bulk: `p_U(k = 7, n = 125040) ≤ 3.132e-04`. -/
theorem cp_upper_q103_bulk : binomCDF 125040 7 (3132 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 125040) (k := 7) (a := 3132) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_bulk : 1 / 3000000000 < binomCDF 125040 7 (3131 / 10000000) := by
  have h := cpCheckGt_sound (n := 125040) (k := 7) (a := 3131) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types R2: `p_U(k = 3, n = 125040) ≤ 2.429e-04`. -/
theorem cp_upper_q103_R2 : binomCDF 125040 3 (2429 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 125040) (k := 3) (a := 2429) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_R2 : 1 / 3000000000 < binomCDF 125040 3 (2428 / 10000000) := by
  have h := cpCheckGt_sound (n := 125040) (k := 3) (a := 2428) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types R1: `p_U(k = 12, n = 187560) ≤ 2.599e-04`. -/
theorem cp_upper_q103_R1 : binomCDF 187560 12 (2599 / 10000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 187560) (k := 12) (a := 2599) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q103_R1 : 1 / 3000000000 < binomCDF 187560 12 (2598 / 10000000) := by
  have h := cpCheckGt_sound (n := 187560) (k := 12) (a := 2598) (b := 10000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

end QECML
