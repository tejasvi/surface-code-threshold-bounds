import QECML.TwoD.HeadlineE329
import QECML.TwoD.HeadlineMain
import QECML.S3.CertSeqK
import QECML.S3.ThresholdK

/-!
# The bound and the threshold at q = 0.103 (seven types of width 2, `ε* = 3.29e-4`)

The statements for a certificate at q = 0.103 with the bad-block level `ε* = 3.29e-4` and the constants
`constsE329 = (C1, s1, C2, s2, H0, nyMin) = (36, 0.1, 3.8e4, 0.015, 40, 41)` of the 2D lemma `h2d_E329`. The block types
are the seven types of width 2 (`HtypeK 2`, `HstatK 2`), as for q = 0.102.

The registered certificate has block side `L = 352` and window radius `R = 527` (so `D = 6`) and the sequential
design of `CertQ103`.

* `S3Fam.theoremB_E329`, `S3Fam.threshold_E329`: Theorem B and the square-code threshold for every family with `D = 6`
  and `L ≥ 2`, from the solver weight bounds, `Hcov` and `HstatK 2 qs 3.29e-4`.
* `theoremB_q103_main`, `threshold_q103_main`: for the stage-1 program with V6, `Hcov`, `D = 6`, `L ≥ 2` and
  `HstatK 2 0.103 3.29e-4`, for every `q ≤ 0.103`, `W ≥ 1`, `H ≥ 41 L`:
  `P_ML,q(fail; W, H) ≤ 36 n_x e^{-0.1 (n_y - 40)} + 3.8·10⁴ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
  `n_y = ⌊H/L⌋`; and the threshold along square codes. The later stages use a minimum-weight solver with unit weights.
* `theoremB_certified_q103_seq`: under a sequential design (looks `J`, sample sizes `n j`, cutoffs `k j`, level `α`
  per look, all parameters here; `CertQ103` fixes the registered ones) and the binomial model of the counts at each look, either
  the conclusion of `theoremB_q103_main` holds or the design accepts with probability at most `|J| α`
  (intersection–union: if the conclusion fails, some type has a true rate above `3.29e-4`, and the design accepts
  only if that type is accepted at some look).
-/

open Filter Topology Finset Classical

namespace QECML

namespace S3Fam

variable (fam : S3Fam)

/-- **Theorem B for the seven types of width 2 at `ε = 3.29e-4`** (`D = 6`, `L ≥ 2`): the solver weight bounds, `Hcov`
and `HstatK 2 qs 3.29e-4` give, for every `q ≤ qs ≤ 1/2`, `W ≥ 1` and `H ≥ 41 L`, the bound `constsE329` at
`(max(6, ⌈W/L⌉), ⌊H/L⌋)`. -/
theorem theoremB_E329 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3.29e-4)
    {q : ℝ} (hq : q ≤ qs) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * fam.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ constsE329.eval (nxOfN 6 fam.L W) (nyOf fam.L H) :=
  fam.theoremB_of_hypsK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsE329 hqs0 hqs
    (by norm_num [constsE329]) (fam.h2d_E329 hD hL2 Z hw0 hwb hwh hqs0 (by linarith))
    (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs) hstat hq hW hH

/-- **Threshold for the seven types of width 2 at `ε = 3.29e-4`**: under the hypotheses of `theoremB_E329`, for every
`q ∈ [0, qs]` the ML failure probability of the square planar code of side `H` tends to `0`. -/
theorem threshold_E329 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3.29e-4)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ qs) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  fam.pML_square_tendsto_zeroK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsE329
    (by norm_num [constsE329]) (by norm_num [constsE329]) (by norm_num [constsE329]) (by norm_num [constsE329]) hqs0 hqs
    (by norm_num [constsE329]) (fam.h2d_E329 hD hL2 Z hw0 hwb hwh hqs0 (by linarith))
    (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs) hstat hq0 hq

end S3Fam

/-- **The bound at q = 0.103 for the stage-1 program**: V6, `Hcov`, `D = 4 + ⌊2R/L⌋ = 6`, `L ≥ 2` and
`HstatK 2 0.103 3.29e-4` give, for every `q ≤ 0.103`, `W ≥ 1`, `H ≥ 41 L`:
`P_ML,q(fail; W, H) ≤ 36 n_x e^{-0.1 (n_y - 40)} + 3.8·10⁴ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
`n_y = ⌊H/L⌋`. -/
theorem theoremB_q103_main (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.103 3.29e-4)
    {q : ℝ} (hq : q ≤ 0.103) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      36 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        3.8e4 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  (sp.toFam hV6).theoremB_E329 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq hW hH

/-- **The threshold at q = 0.103 for the stage-1 program** (square codes): under the hypotheses of
`theoremB_q103_main`, for every `q ∈ [0, 0.103]` the ML failure probability tends to `0`. -/
theorem threshold_q103_main (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.103 3.29e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.103) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  (sp.toFam hV6).threshold_E329 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq0 hq

/-- The conclusion of `theoremB_q103_main` for a block side `L`. -/
def TheoremQ103Concl (L : ℕ) : Prop :=
  ∀ (q : ℝ), q ≤ 0.103 → ∀ (W H : ℕ), 1 ≤ W → 41 * L ≤ H →
    pMLPlanar (W - 1) (H - 1) q ≤
      36 * (nxOfN 6 L W : ℝ) * Real.exp (-0.1 * ((nyOf L H : ℝ) - 40)) +
        3.8e4 * (nxOfN 6 L W : ℝ) * Real.exp (-0.015 * ((nyOf L H : ℝ) - 40))

/-- **The bound at q = 0.103, certified under a sequential design**: for looks `J` with sample sizes `n j`, cutoffs
`k j` and `F(k j; n j, 3.29e-4) ≤ α`, under the binomial model of the counts at each look with the true reference rates
at q = 0.103, either the conclusion of `theoremB_q103_main` holds, or the design (every type accepted at some look)
accepts with probability at most `|J| α` (`certified_seqK_iut`). -/
theorem theoremB_certified_q103_seq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (n k : J → ℕ) (hk : ∀ j, k j < n j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.103 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.103 t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ j, binomCDF (n j) (k j) 3.29e-4 ≤ α) :
    TheoremQ103Concl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k j) then P ω else 0) ≤ Fintype.card J * α :=
  (sp.toFam hV6).certified_seqK_iut 2 (q := 0.103) (ε := 3.29e-4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (C := TheoremQ103Concl sp.L)
    (fun hstat _q hq _W _H hW hH => theoremB_q103_main sp hV6 hD hL2 hcov hstat hq hW hH) P hP n k hk Kc hlaw hcp

end QECML
