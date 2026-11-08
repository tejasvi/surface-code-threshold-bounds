import QECML.CPQ103
import QECML.TwoD.ThresholdWidthQ103

/-!
# The q = 0.103 certificate under the registered sequential design

`theoremB_certified_q103_seq` and `threshold_q103_general_certified_seq` with three looks and level `10⁻⁹ / 3` per
look (`|J| α = 3 · 10⁻⁹ / 3 = 10⁻⁹`: intersection–union, each type at the full level), for the registered
design: sample sizes `looksQ103`, cutoffs `cutsQ103`, kernel checks in `CPQ103`.

* `theoremB_certified_q103_three`, `threshold_q103_certified_three`: the statements for any three looks that pass the
  Clopper–Pearson condition at `10⁻⁹ / 3`.
* `theoremB_certified_q103`, `threshold_q103_certified`: the registered design.
-/

namespace QECML

/-- **The bound at q = 0.103, certified under three looks**: if each look passes the Clopper–Pearson condition at
`10⁻⁹ / 3`, then either the conclusion of `theoremB_q103_main` holds, or the design accepts with probability at most
`10⁻⁹`. -/
theorem theoremB_certified_q103_three (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (n k : Fin 3 → ℕ) (hk : ∀ j, k j < n j) (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (n j - m))
    (hcp : ∀ j, binomCDF (n j) (k j) 3.29e-4 ≤ 1e-9 / 3) :
    TheoremQ103Concl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k j) then P ω else 0) ≤ 1e-9 := by
  rcases theoremB_certified_q103_seq sp hV6 hD hL2 hcov P hP n k hk Kc hlaw hcp with h | h
  · exact Or.inl h
  · right
    have e : (Fintype.card (Fin 3) : ℝ) * (1e-9 / 3) = 1e-9 := by
      rw [Fintype.card_fin]
      norm_num
    rw [e] at h
    convert h using 4

/-- **The threshold at q = 0.103, certified under three looks**: with the hypotheses of
`theoremB_certified_q103_three`, either `ThresholdConclQ103 L` holds or the design accepts with probability at most
`10⁻⁹`. -/
theorem threshold_q103_certified_three (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (n k : Fin 3 → ℕ) (hk : ∀ j, k j < n j) (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (n j - m))
    (hcp : ∀ j, binomCDF (n j) (k j) 3.29e-4 ≤ 1e-9 / 3) :
    ThresholdConclQ103 sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k j) then P ω else 0) ≤ 1e-9 := by
  rcases threshold_q103_general_certified_seq sp hV6 hD hL2 hcov P hP n k hk Kc hlaw hcp with h | h
  · exact Or.inl h
  · right
    have e : (Fintype.card (Fin 3) : ℝ) * (1e-9 / 3) = 1e-9 := by
      rw [Fintype.card_fin]
      norm_num
    rw [e] at h
    convert h using 4

/-- The sample sizes of the three registered looks. -/
def looksQ103 : Fin 3 → ℕ := ![125040, 187560, 250080]

/-- The cutoffs of the three registered looks. -/
def cutsQ103 : Fin 3 → ℕ := ![7, 19, 32]

theorem cuts_lt_looksQ103 : ∀ j, cutsQ103 j < looksQ103 j := by decide

/-- The Clopper–Pearson condition of the three registered looks at `10⁻⁹ / 3`. -/
theorem cp_q103 : ∀ j, binomCDF (looksQ103 j) (cutsQ103 j) 3.29e-4 ≤ 1e-9 / 3 := by
  intro j
  fin_cases j
  · exact cp_accept_q103_j1
  · exact cp_accept_q103_j2
  · exact cp_accept_q103_j3

/-- **The bound at q = 0.103, certified under the registered design**: under the binomial model of the counts at the
registered looks, either the conclusion of `theoremB_q103_main` holds, or the design accepts with probability at most
`10⁻⁹`. -/
theorem theoremB_certified_q103 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ103 j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (looksQ103 j - m)) :
    TheoremQ103Concl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ103 j) then P ω else 0) ≤ 1e-9 :=
  theoremB_certified_q103_three sp hV6 hD hL2 hcov P hP looksQ103 cutsQ103 cuts_lt_looksQ103 Kc hlaw cp_q103

/-- **The threshold at q = 0.103, certified under the registered design**: with the hypotheses of
`theoremB_certified_q103`, either `ThresholdConclQ103 L` holds or the design accepts with probability at most
`10⁻⁹`. -/
theorem threshold_q103_certified (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ103 j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (looksQ103 j - m)) :
    ThresholdConclQ103 sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ103 j) then P ω else 0) ≤ 1e-9 :=
  threshold_q103_certified_three sp hV6 hD hL2 hcov P hP looksQ103 cutsQ103 cuts_lt_looksQ103 Kc hlaw cp_q103

end QECML
