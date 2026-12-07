import QECML.CPQ104
import QECML.CPQ104U
import QECML.TwoD.CertQ104TEN
import QECML.TwoD.CertQ104TEU

/-!
# The q = 0.104 certificate under the registered sequential design

The registered design: sample sizes `looksQ104`
and cutoffs `cutsQ104` per type, levels `S3Fam.levelKCol 2 3 3.29e-4` (`3.29e-4` for the bulk type, `9.87e-4` for the
six edge types). Types are indexed by reference column (`refColK 2`: 0 = L0, 1 = L1, 2 = L2, 3 = bulk, 4 = R2, 5 = R1, 6 = R0). Generated from the registered design.

* `cp_q104`: every type at every look passes `F(c_j; n_j, ε*_t) ≤ 10⁻⁹ / 3` (the cutoffs are the registered
  `c_j = kmax(n_j, ε*_t, 10⁻⁹ / 3)`; `CPQ104`).
* `union_q104`: the registered confidence, per type: `Σ_j F(c_j; n_j, ε*_t) ≤ 10⁻⁹` (`CPQ104U`).
* `theoremB_certified_q104_TE`, `threshold_q104_TE_certified`: **the registered statements**, in the registered per-type
  union form (`CertQ104TEU`): the conclusion of `theoremB_q104_TE` (resp. `ThresholdConclQ104TE`) holds, or the design
  accepts with probability at most `10⁻⁹`.
* `theoremB_certified_q104_TE_perlook`, `threshold_q104_TE_certified_perlook`: the same conclusion from the per-look
  split (`|J| α = 3 · 10⁻⁹ / 3`, `CertQ104TEN`), which holds since every look passes `10⁻⁹ / 3`; not the registered
  form.
-/

namespace QECML

/-- The sample sizes of the three registered looks, per type (rows L0, L1, L2, bulk, R2, R1, R0). -/
def looksQ104 : Fin 7 → Fin 3 → ℕ :=
  ![![37520, 56280, 75040],
    ![37520, 56280, 75040],
    ![37520, 56280, 75040],
    ![125040, 187560, 250080],
    ![37520, 56280, 75040],
    ![37520, 56280, 75040],
    ![37520, 56280, 75040]]

/-- The cutoffs of the three registered looks, per type (rows L0, L1, L2, bulk, R2, R1, R0). -/
def cutsQ104 : Fin 7 → Fin 3 → ℕ :=
  ![![5, 15, 27], ![5, 15, 27], ![5, 15, 27], ![7, 19, 32], ![5, 15, 27], ![5, 15, 27], ![5, 15, 27]]

theorem cuts_lt_looksQ104 : ∀ t j, cutsQ104 t j < looksQ104 t j := by decide

/-- The edge level: `3 · 3.29e-4 = 9.87e-4`. -/
theorem edge_level_q104 : (3 : ℝ) * 3.29e-4 = 9.87e-4 := by norm_num

theorem levelKCol_q104_nonneg (t : Fin 7) : 0 ≤ S3Fam.levelKCol 2 3 3.29e-4 t := by
  unfold S3Fam.levelKCol; split_ifs <;> norm_num

theorem levelKCol_q104_le_one (t : Fin 7) : S3Fam.levelKCol 2 3 3.29e-4 t ≤ 1 := by
  unfold S3Fam.levelKCol; split_ifs <;> norm_num

/-- The Clopper–Pearson condition of every type at every registered look at `10⁻⁹ / 3`, against the type's level. -/
theorem cp_q104 : ∀ t j, binomCDF (looksQ104 t j) (cutsQ104 t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ 1e-9 / 3 := by
  intro t j
  fin_cases t <;> fin_cases j
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3
  · show binomCDF 125040 7 3.29e-4 ≤ 1e-9 / 3
    exact cp_accept_q104_bulk_j1
  · show binomCDF 187560 19 3.29e-4 ≤ 1e-9 / 3
    exact cp_accept_q104_bulk_j2
  · show binomCDF 250080 32 3.29e-4 ≤ 1e-9 / 3
    exact cp_accept_q104_bulk_j3
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3
  · show binomCDF 37520 5 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j1
  · show binomCDF 56280 15 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j2
  · show binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9 / 3
    rw [edge_level_q104]
    exact cp_accept_q104_edge_j3

/-- **The registered confidence, per type**: `Σ_j F(c_j; n_j, ε*_t) ≤ 10⁻⁹` for every type. -/
theorem union_q104 : ∀ t, ∑ j, binomCDF (looksQ104 t j) (cutsQ104 t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ 1e-9 := by
  intro t
  rw [Fin.sum_univ_three]
  fin_cases t
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge
  · show binomCDF 125040 7 3.29e-4 + binomCDF 187560 19 3.29e-4 + binomCDF 250080 32 3.29e-4 ≤ 1e-9
    exact union_q104_bulk
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge
  · show binomCDF 37520 5 (3 * 3.29e-4) + binomCDF 56280 15 (3 * 3.29e-4) + binomCDF 75040 27 (3 * 3.29e-4) ≤ 1e-9
    rw [edge_level_q104]
    exact union_q104_edge

/-- **The bound at q = 0.104, certified under the registered design** (the registered per-type union form): under the
binomial model of the counts at the registered looks (per-type sample sizes), either the conclusion of
`theoremB_q104_TE` holds, or the design accepts with probability at most `10⁻⁹`. -/
theorem theoremB_certified_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m)) :
    TheoremQ104TEConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9 := by
  rcases theoremB_certified_q104_TE_useq sp hV6 hD hL2 hcov P hP looksQ104 cutsQ104 cuts_lt_looksQ104 Kc hlaw
    union_q104 with h | h
  · exact Or.inl h
  · right
    convert h using 4

/-- **The threshold at q = 0.104, certified under the registered design** (the registered per-type union form): with the
hypotheses of `theoremB_certified_q104_TE`, either `ThresholdConclQ104TE L` holds or the design accepts with
probability at most `10⁻⁹`. -/
theorem threshold_q104_TE_certified (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m)) :
    ThresholdConclQ104TE sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9 := by
  rcases threshold_q104_TE_general_certified_useq sp hV6 hD hL2 hcov P hP looksQ104 cutsQ104 cuts_lt_looksQ104 Kc
    hlaw union_q104 with h | h
  · exact Or.inl h
  · right
    convert h using 4

/-- The bound at q = 0.104 from the per-look split `10⁻⁹ / 3` (not the registered form; every look passes it). -/
theorem theoremB_certified_q104_TE_perlook (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m)) :
    TheoremQ104TEConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9 := by
  rcases theoremB_certified_q104_TE_seqN sp hV6 hD hL2 hcov P hP looksQ104 cutsQ104 cuts_lt_looksQ104 Kc hlaw
    cp_q104 with h | h
  · exact Or.inl h
  · right
    have e : (Fintype.card (Fin 3) : ℝ) * (1e-9 / 3) = 1e-9 := by
      rw [Fintype.card_fin]
      norm_num
    rw [e] at h
    convert h using 4

/-- The threshold at q = 0.104 from the per-look split `10⁻⁹ / 3` (not the registered form; every look passes it). -/
theorem threshold_q104_TE_certified_perlook (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ104 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (looksQ104 t j - m)) :
    ThresholdConclQ104TE sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ cutsQ104 t j) then P ω else 0) ≤ 1e-9 := by
  rcases threshold_q104_TE_general_certified_seqN sp hV6 hD hL2 hcov P hP looksQ104 cutsQ104 cuts_lt_looksQ104 Kc
    hlaw cp_q104 with h | h
  · exact Or.inl h
  · right
    have e : (Fintype.card (Fin 3) : ℝ) * (1e-9 / 3) = 1e-9 := by
      rw [Fintype.card_fin]
      norm_num
    rw [e] at h
    convert h using 4

end QECML
