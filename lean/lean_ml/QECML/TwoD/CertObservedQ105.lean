import QECML.TwoD.CertQ105
import QECML.TwoD.CertObserved

/-!
# The accepted q = 0.105 certificate (κ_e = 4.8): the observed counts at the accepting looks

The registered analysis of the run of the registered design: L = 650, R = 974, looks `looksQ105`, cutoffs `cutsQ105` and activity flags
`actQ105` per type, levels `3.62e-4` (bulk) and `4.8 · 3.62e-4` (edges), `10⁻⁹ / 3` per look: accepted, each
type at the first look with a count at most the cutoff (bulk 4 at look 2, L0 2 at look 2, L1 1 at look 2, L2 2 at look 2, R0 2 at look 2, R1 0 at look 1, R2 0 at look 1). In the indexing of `CertQ105` (`refColK 2`: 0 = L0, 1 = L1,
2 = L2, 3 = bulk, 4 = R2, 5 = R1, 6 = R0), `obsLookQ105` is the accepting look (0-based), `obsKQ105` the count there and
`obsK1Q105` the count at the first look. Generated from the analysis output.

* `obs_act_q105`, `obs_accept_q105`: each type's accepting look is active and its count there is at most the cutoff.
* `obs_first_q105`: the accepting look is the first look with a count at most the cutoff.
* `obs_cp_q105`: for every type, `F(k_t; n_t, level_t) ≤ 10⁻⁹ / 3` at its accepting look.
* `obs_in_accept_q105`: an outcome with these counts at the accepting looks lies in the acceptance event
  `∀ t, ∃ j, actQ105 t j = true ∧ K t j ≤ cutsQ105 t j` of `theoremB_certified_q105_M3c`.
* `theoremB_certified_q105_M3c_obs`, `threshold_q105_M3c_certified_obs`: the certified statements instantiated with the
  observed counts: the conclusion holds, or the observed outcome lies in an acceptance event of probability at most
  `10⁻⁹`.
* `cp_upper_q105_*`, `cp_tight_q105_*`: the exact one-sided Clopper–Pearson upper bounds at level `10⁻⁹ / 3` of the
  observed pairs, rounded up to a multiple of `10⁻⁸`: the cross-check of the eps_hat values of `CPQ105H`: eps_hat is the quoted bound for L0, L2, R0, R1, R2 and the quoted bound plus `10⁻⁸` for bulk, L1 (eps_hat is the least multiple of `10⁻⁸` at or above `p_U` plus the shift,
  which is below `10⁻⁸`).
-/

open Finset

namespace QECML

/-- The accepting look of each type (0-based), indexed by reference column (L0, L1, L2, bulk, R2, R1, R0). -/
def obsLookQ105 : Fin 7 → Fin 3 := ![1, 1, 1, 1, 0, 0, 1]

/-- The observed bad-block counts at each type's accepting look. -/
def obsKQ105 : Fin 7 → ℕ := ![2, 1, 2, 4, 0, 0, 2]

/-- The observed bad-block counts at the first look. -/
def obsK1Q105 : Fin 7 → ℕ := ![2, 1, 2, 2, 0, 0, 1]

/-- Each type's accepting look is active. -/
theorem obs_act_q105 : ∀ t, actQ105 t (obsLookQ105 t) = true := by decide

/-- **The observed counts pass the registered cutoffs**: each type's count at its accepting look is at most that
look's cutoff. -/
theorem obs_accept_q105 : ∀ t, obsKQ105 t ≤ cutsQ105 t (obsLookQ105 t) := by decide

/-- **The registered sequential rule**: a type accepted at the first look has the same count there; a type accepted
at the second look either had an inactive first look or a count above its first cutoff there. -/
theorem obs_first_q105 : ∀ t, (obsLookQ105 t = 0 → obsKQ105 t = obsK1Q105 t) ∧
    (obsLookQ105 t ≠ 0 → (actQ105 t 0 = true → cutsQ105 t 0 < obsK1Q105 t)) := by decide

/-- **Each type's Clopper–Pearson condition at its accepting look**: `F(k_t; n_t, level_t) ≤ 10⁻⁹ / 3`. -/
theorem obs_cp_q105 : ∀ t, binomCDF (looksQ105 t (obsLookQ105 t)) (obsKQ105 t) (S3Fam.levelKCol 2 4.8 3.62e-4 t) ≤
    1e-9 / 3 := by
  intro t
  fin_cases t
  · show binomCDF 18840 2 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (2 : ℕ) ≤ 4) (by norm_num) (by norm_num)).trans cpA_q105_edge_j2
  · show binomCDF 18840 1 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (1 : ℕ) ≤ 4) (by norm_num) (by norm_num)).trans cpA_q105_edge_j2
  · show binomCDF 18840 2 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (2 : ℕ) ≤ 4) (by norm_num) (by norm_num)).trans cpA_q105_edge_j2
  · show binomCDF 112560 4 3.62e-4 ≤ 1e-9 / 3
    exact (binomCDF_mono_k (by norm_num : (4 : ℕ) ≤ 7) (by norm_num) (by norm_num)).trans cpA_q105_bulk_j2
  · show binomCDF 12560 0 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (0 : ℕ) ≤ 0) (by norm_num) (by norm_num)).trans cpA_q105_edge_j1
  · show binomCDF 12560 0 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (0 : ℕ) ≤ 0) (by norm_num) (by norm_num)).trans cpA_q105_edge_j1
  · show binomCDF 18840 2 (4.8 * 3.62e-4) ≤ 1e-9 / 3
    rw [edge_level_q105]
    exact (binomCDF_mono_k (by norm_num : (2 : ℕ) ≤ 4) (by norm_num) (by norm_num)).trans cpA_q105_edge_j2

/-- An outcome whose counts at the accepting looks are the observed ones lies in the acceptance event. -/
theorem obs_in_accept_q105 {Ω : Type*} (Kc : Fin 7 → Fin 3 → Ω → ℕ) (ω₀ : Ω)
    (hobs : ∀ t, Kc t (obsLookQ105 t) ω₀ = obsKQ105 t) : ∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω₀ ≤ cutsQ105 t j :=
  fun t => ⟨obsLookQ105 t, obs_act_q105 t, (hobs t).symm ▸ obs_accept_q105 t⟩

/-- **The bound at q = 0.105 (κ_e = 4.8), certified, instantiated with the observed counts**: under the binomial model of the
counts at the registered looks, for an outcome `ω₀` with the observed counts at the accepting looks, either the
conclusion of `theoremB_q105_M3c` holds, or `ω₀` lies in the acceptance event and that event has probability at most
`10⁻⁹`. -/
theorem theoremB_certified_q105_M3c_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ105 t) ω₀ = obsKQ105 t) :
    TheoremQ105M3cConcl sp.L ∨ ((∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω₀ ≤ cutsQ105 t j) ∧
      (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9) := by
  rcases theoremB_certified_q105_M3c sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q105 Kc ω₀ hobs, h⟩

/-- **The threshold at q = 0.105 (κ_e = 4.8), certified, instantiated with the observed counts**: with the hypotheses of
`theoremB_certified_q105_M3c_obs`, either `ThresholdQ105M3cConcl` holds, or `ω₀` lies in the acceptance event and that
event has probability at most `10⁻⁹`. -/
theorem threshold_q105_M3c_certified_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ105 t) ω₀ = obsKQ105 t) :
    ThresholdQ105M3cConcl ∨ ((∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω₀ ≤ cutsQ105 t j) ∧
      (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9) := by
  rcases threshold_q105_M3c_certified sp hV6 hD hL2 hcov P hP Kc hlaw with h | h
  · exact Or.inl h
  · exact Or.inr ⟨obs_in_accept_q105 Kc ω₀ hobs, h⟩

/-! ## The quoted Clopper–Pearson upper bounds

For each observed pair `(n, k)` at an accepting look, the exact one-sided upper bound `p_U` at level `10⁻⁹ / 3` (the root
of `F(k; n, p) = 10⁻⁹ / 3`) is quoted rounded up to a multiple `u` of `10⁻⁸`. Since `F(k; n, ·)` is antitone on
`[0, 1]`, `F(k; n, u) ≤ 10⁻⁹ / 3` gives `p_U ≤ u`, and `10⁻⁹ / 3 < F(k; n, u - 10⁻⁸)` gives `p_U > u - 10⁻⁸`.
Kernel evaluations (`decide +kernel`). -/

/-- Type bulk: `p_U(k = 4, n = 112,560) ≤ 0.00029067`. -/
theorem cp_upper_q105_bulk : binomCDF 112560 4 (29067 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 112560) (k := 4) (a := 29067) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type bulk: `p_U(k = 4, n = 112,560) > 0.00029066`. -/
theorem cp_tight_q105_bulk : 1 / 3000000000 < binomCDF 112560 4 (29066 / 100000000) := by
  have h := cpCheckGt_sound (n := 112560) (k := 4) (a := 29066) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types L0, L2, R0: `p_U(k = 2, n = 18,840) ≤ 0.00147747`. -/
theorem cp_upper_q105_L0_L2_R0 : binomCDF 18840 2 (147747 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 18840) (k := 2) (a := 147747) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types L0, L2, R0: `p_U(k = 2, n = 18,840) > 0.00147746`. -/
theorem cp_tight_q105_L0_L2_R0 : 1 / 3000000000 < binomCDF 18840 2 (147746 / 100000000) := by
  have h := cpCheckGt_sound (n := 18840) (k := 2) (a := 147746) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type L1: `p_U(k = 1, n = 18,840) ≤ 0.00133053`. -/
theorem cp_upper_q105_L1 : binomCDF 18840 1 (133053 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 18840) (k := 1) (a := 133053) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Type L1: `p_U(k = 1, n = 18,840) > 0.00133052`. -/
theorem cp_tight_q105_L1 : 1 / 3000000000 < binomCDF 18840 1 (133052 / 100000000) := by
  have h := cpCheckGt_sound (n := 18840) (k := 1) (a := 133052) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types R1, R2: `p_U(k = 0, n = 12,560) ≤ 0.00173591`. -/
theorem cp_upper_q105_R1_R2 : binomCDF 12560 0 (173591 / 100000000) ≤ 1 / 3000000000 := by
  have h := cpCheck_sound (n := 12560) (k := 0) (a := 173591) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

/-- Types R1, R2: `p_U(k = 0, n = 12,560) > 0.00173590`. -/
theorem cp_tight_q105_R1_R2 : 1 / 3000000000 < binomCDF 12560 0 (173590 / 100000000) := by
  have h := cpCheckGt_sound (n := 12560) (k := 0) (a := 173590) (b := 100000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

end QECML
