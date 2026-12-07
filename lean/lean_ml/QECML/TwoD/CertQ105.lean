import QECML.CPQ105U
import QECML.TwoD.CertQ105G

/-!
# The q = 0.105 certificate (κ_e = 4.8) under the registered sequential design

The registered design: sample sizes `looksQ105`, cutoffs `cutsQ105` and activity
flags `actQ105` per type and look (a registered cutoff `-1` is an inactive look: `actQ105 = false`, cutoff `0` unused),
levels `S3Fam.levelKCol 2 4.8 3.62e-4` (`3.62e-4` for the bulk type, `4.8 · 3.62e-4 = 1.7376e-3` for the six edge
types). Types are indexed by reference column (`refColK 2`: 0 = L0, 1 = L1, 2 = L2, 3 = bulk, 4 = R2, 5 = R1, 6 = R0). Generated from the registered design.

* `union_q105`: the registered confidence, per type: `Σ_{j active} F(c_j; n_j, ε*_t) ≤ 10⁻⁹` (`CPQ105U`).
* `theoremB_certified_q105_M3c`, `threshold_q105_M3c_certified`: the registered statements in the registered per-type union
  form (`CertQ105G`): the conclusion of `theoremB_q105_M3c` (resp. `threshold_q105_M3c`) holds, or the design accepts
  with probability at most `10⁻⁹`.
-/

open Finset Classical Filter Topology

namespace QECML

/-- The sample sizes of the three registered looks, per type (rows L0, L1, L2, bulk, R2, R1, R0). -/
def looksQ105 : Fin 7 → Fin 3 → ℕ :=
  ![![12560, 18840, 25120],
    ![12560, 18840, 25120],
    ![12560, 18840, 25120],
    ![75040, 112560, 150080],
    ![12560, 18840, 25120],
    ![12560, 18840, 25120],
    ![12560, 18840, 25120]]

/-- The cutoffs of the three registered looks, per type (rows L0, L1, L2, bulk, R2, R1, R0; `0` at an inactive look). -/
def cutsQ105 : Fin 7 → Fin 3 → ℕ :=
  ![![0, 4, 9], ![0, 4, 9], ![0, 4, 9], ![1, 7, 15], ![0, 4, 9], ![0, 4, 9], ![0, 4, 9]]

/-- The active looks, per type (rows L0, L1, L2, bulk, R2, R1, R0): `false` where the registered cutoff is `-1`. -/
def actQ105 : Fin 7 → Fin 3 → Bool :=
  ![![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true], ![true, true, true]]

theorem cuts_lt_looksQ105 : ∀ t j, cutsQ105 t j < looksQ105 t j := by decide

/-- The edge level: `4.8 · 3.62e-4 = 1.7376e-3`. -/
theorem edge_level_q105 : (4.8 : ℝ) * 3.62e-4 = 1.7376e-3 := by norm_num

/-- **The registered confidence, per type**: `Σ_{j active} F(c_j; n_j, ε*_t) ≤ 10⁻⁹` for every type. -/
theorem union_q105 : ∀ t, ∑ j, (if actQ105 t j = true then
    binomCDF (looksQ105 t j) (cutsQ105 t j) (S3Fam.levelKCol 2 4.8 3.62e-4 t) else 0) ≤ 1e-9 := by
  intro t
  rw [Fin.sum_univ_three]
  fin_cases t
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]
  · show binomCDF 75040 1 3.62e-4 + binomCDF 112560 7 3.62e-4 + binomCDF 150080 15 3.62e-4 ≤ 1e-9
    linarith [union_q105_bulk]
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]
  · show binomCDF 12560 0 (4.8 * 3.62e-4) + binomCDF 18840 4 (4.8 * 3.62e-4) + binomCDF 25120 9 (4.8 * 3.62e-4) ≤ 1e-9
    rw [edge_level_q105]
    linarith [union_q105_edge]

/-- **The bound at q = 0.105 (κ_e = 4.8), certified under the registered design** (the registered per-type union form): under the
binomial model of the counts at the registered looks, either the conclusion of `theoremB_q105_M3c` holds, or the design
accepts with probability at most `10⁻⁹`. -/
theorem theoremB_certified_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m)) :
    TheoremQ105M3cConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9 := by
  rcases theoremB_certified_q105_M3c_useq sp hV6 hD hL2 hcov P hP looksQ105 cutsQ105 actQ105 cuts_lt_looksQ105 Kc
    hlaw union_q105 with h | h
  · exact Or.inl h
  · right
    convert h using 4

/-- **The threshold at q = 0.105 (κ_e = 4.8), certified under the registered design** (the registered per-type union form): with
the hypotheses of `theoremB_certified_q105_M3c`, either `ThresholdQ105M3cConcl` holds or the design accepts with
probability at most `10⁻⁹`. -/
theorem threshold_q105_M3c_certified (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m)) :
    ThresholdQ105M3cConcl ∨ (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9 := by
  rcases threshold_q105_M3c_certified_useq sp hV6 hD hL2 hcov P hP looksQ105 cutsQ105 actQ105 cuts_lt_looksQ105 Kc
    hlaw union_q105 with h | h
  · exact Or.inl h
  · right
    convert h using 4

end QECML
