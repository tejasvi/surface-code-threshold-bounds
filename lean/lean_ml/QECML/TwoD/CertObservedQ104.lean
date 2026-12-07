import QECML.TwoD.CertQ104
import QECML.TwoD.CertObserved

/-!
# The accepted q = 0.104 certificate: the observed counts at the accepting looks

The registered analysis of the run of the registered design: L = 472, R = 707, looks `looksQ104` and
cutoffs `cutsQ104` per type, levels `3.29e-4` (bulk) and `9.87e-4` (edges), `10⁻⁹ / 3` per look: accepted, each type at the first look with a count at most the cutoff (bulk 14 at look 2, L0 2 at look 1, L1 2 at look 1, L2 5 at look 1, R0 2 at look 1, R1 1 at look 1, R2 0 at look 1). In the indexing of the reference blocks
(`refColK 2`: 0 = L0, 1 = L1, 2 = L2, 3 = bulk, 4 = R2, 5 = R1, 6 = R0; the labels follow the frame of the registered design: Lk at block column k from the left smooth side, Rk at block column k from the right smooth side, the reference block of type t at block column a = 0..6 for L0, L1, L2, bulk, R2, R1, R0, so R0 is the rightmost column) the accepting looks are `obsLookQ104` (0-based), the counts there `obsKQ104`, and the counts at
the first look `obsK1Q104`. Generated from the analysis output.

* `obs_accept_q104`: each type's count at its accepting look is at most that look's cutoff (kernel evaluation).
* `obs_first_q104`: the accepting look is the first look with a count at most the cutoff (the bulk type, accepted at
  look 2, has a count above `cutsQ104 3 0` at look 1).
* `obs_cp_q104`: for every type, `F(k_t; n_t, level_t) ≤ 10⁻⁹ / 3` at its accepting look.
* `obs_in_accept_q104`: an outcome with these counts at the accepting looks lies in the acceptance event
  `∀ t, ∃ j, K t j ≤ cutsQ104 t j` of `theoremB_certified_q104_TE`.
* `theoremB_certified_q104_TE_obs`, `threshold_q104_TE_certified_obs`: the certified statements instantiated with the
  observed counts: the conclusion holds, or the observed outcome lies in an acceptance event of probability at most
  `10⁻⁹`.
* `cp_upper_q104_*`, `cp_tight_q104_*`: the exact one-sided Clopper–Pearson upper bounds at level `10⁻⁹ / 3` of the
  observed pairs, rounded up at five digits: the cross-check of the eps_hat values (checked with the rounding shift in `CPQ104U`); the values agree.
-/

open Finset

namespace QECML

/-- The accepting look of each type (0-based), indexed by reference column (L0, L1, L2, bulk, R2, R1, R0). -/
def obsLookQ104 : Fin 7 → Fin 3 := ![0, 0, 0, 1, 0, 0, 0]

/-- The observed bad-block counts at each type's accepting look. -/
def obsKQ104 : Fin 7 → ℕ := ![2, 2, 5, 14, 0, 1, 2]

/-- The observed bad-block counts at the first look. -/
def obsK1Q104 : Fin 7 → ℕ := ![2, 2, 5, 11, 0, 1, 2]

/-- **The observed counts pass the registered cutoffs**: each type's count at its accepting look is at most that
look's cutoff. -/
theorem obs_accept_q104 : ∀ t, obsKQ104 t ≤ cutsQ104 t (obsLookQ104 t) := by decide

/-- **The registered sequential rule**: a type accepted at the first look has the same count there; a type accepted
later has a count above its first cutoff at the first look. -/
theorem obs_first_q104 : ∀ t, (obsLookQ104 t = 0 → obsKQ104 t = obsK1Q104 t) ∧
    (obsLookQ104 t ≠ 0 → cutsQ104 t 0 < obsK1Q104 t) := by decide

/-- **Each type's Clopper–Pearson condition at its accepting look**: `F(k_t; n_t, level_t) ≤ 10⁻⁹ / 3`. -/
theorem obs_cp_q104 : ∀ t, binomCDF (looksQ104 t (obsLookQ104 t)) (obsKQ104 t) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤
    1e-9 / 3 := fun t =>
  (binomCDF_mono_k (obs_accept_q104 t) (levelKCol_q104_nonneg t) (levelKCol_q104_le_one t)).trans (cp_q104 _ _)

/-- An outcome whose counts at the accepting looks are the observed ones lies in the acceptance event. -/
theorem obs_in_accept_q104 {Ω : Type*} (Kc : Fin 7 → Fin 3 → Ω → ℕ) (ω₀ : Ω)
    (hobs : ∀ t, Kc t (obsLookQ104 t) ω₀ = obsKQ104 t) : ∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ104 t j := fun t =>
  ⟨obsLookQ104 t, (hobs t).symm ▸ obs_accept_q104 t⟩

/-- **The bound at q = 0.104, certified, instantiated with the observed counts**: under the binomial model of the
counts at the registered looks, for an outcome `ω₀` with the observed counts at the accepting looks, either the
conclusion of `theoremB_q104_TE` holds, or `ω₀` lies in the acceptance event and that event has probability at most
`10⁻⁹`. -/
theorem theoremB_certified_q104_TE_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ104 t) ω₀ = obsKQ104 t) :
    TheoremQ104TEConcl sp.L ∨ ((∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ104 t j) ∧
      (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9) := by
  rcases theoremB_certified_q104_TE sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q104 Kc ω₀ hobs, h⟩

/-- **The threshold at q = 0.104, certified, instantiated with the observed counts**: with the hypotheses of
`theoremB_certified_q104_TE_obs`, either `ThresholdConclQ104TE L` holds, or `ω₀` lies in the acceptance event and that
event has probability at most `10⁻⁹`. -/
theorem threshold_q104_TE_certified_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ104 t) ω₀ = obsKQ104 t) :
    ThresholdConclQ104TE sp.L ∨ ((∀ t, ∃ j, Kc t j ω₀ ≤ cutsQ104 t j) ∧
      (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9) := by
  rcases threshold_q104_TE_certified sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q104 Kc ω₀ hobs, h⟩

/-! ## The quoted Clopper–Pearson upper bounds

For each observed pair `(n, k)` at an accepting look, the exact one-sided upper bound `p_U` at level `10⁻⁹ / 3` (the
root of `F(k; n, p) = 10⁻⁹ / 3`) is quoted rounded up at five digits. Since `F(k; n, ·)` is antitone on `[0, 1]`,
`F(k; n, u) ≤ 10⁻⁹ / 3` gives `p_U ≤ u`, and `10⁻⁹ / 3 < F(k; n, u - 10⁻⁸)` gives `p_U > u - 10⁻⁸`: the quoted values
are the correctly rounded-up bounds. Kernel evaluations (`decide +kernel`). -/

/-- Types L0, L1, R0: `p_U(k = 2, n = 37520) ≤ 7.4214e-04`. -/
theorem cp_upper_q104_L0_L1_R0 : binomCDF 37520 2 (74214 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 37520) (k := 2) (a := 74214) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q104_L0_L1_R0 : 1 / 3000000000 < binomCDF 37520 2 (74213 / 100000000) := by
  have h := cpCheckGt_sound (n := 37520) (k := 2) (a := 74213) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type L2: `p_U(k = 5, n = 37520) ≤ 9.3124e-04`. -/
theorem cp_upper_q104_L2 : binomCDF 37520 5 (93124 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 37520) (k := 5) (a := 93124) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q104_L2 : 1 / 3000000000 < binomCDF 37520 5 (93123 / 100000000) := by
  have h := cpCheckGt_sound (n := 37520) (k := 5) (a := 93123) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type bulk: `p_U(k = 14, n = 187560) ≤ 2.7905e-04`. -/
theorem cp_upper_q104_bulk : binomCDF 187560 14 (27905 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 187560) (k := 14) (a := 27905) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q104_bulk : 1 / 3000000000 < binomCDF 187560 14 (27904 / 100000000) := by
  have h := cpCheckGt_sound (n := 187560) (k := 14) (a := 27904) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type R2: `p_U(k = 0, n = 37520) ≤ 5.8144e-04`. -/
theorem cp_upper_q104_R2 : binomCDF 37520 0 (58144 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 37520) (k := 0) (a := 58144) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q104_R2 : 1 / 3000000000 < binomCDF 37520 0 (58143 / 100000000) := by
  have h := cpCheckGt_sound (n := 37520) (k := 0) (a := 58143) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type R1: `p_U(k = 1, n = 37520) ≤ 6.6832e-04`. -/
theorem cp_upper_q104_R1 : binomCDF 37520 1 (66832 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 37520) (k := 1) (a := 66832) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q104_R1 : 1 / 3000000000 < binomCDF 37520 1 (66831 / 100000000) := by
  have h := cpCheckGt_sound (n := 37520) (k := 1) (a := 66831) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

end QECML
