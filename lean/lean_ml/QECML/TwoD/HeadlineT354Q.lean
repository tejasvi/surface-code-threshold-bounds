import QECML.TwoD.HeadlineT354
import QECML.TwoD.HeadlineMain
import QECML.S3.ThresholdK

/-!
# The bound and the threshold with the tracked family bound (`ε* = 3.54e-4`)

The statements with the bad-block level `ε* = 3.54e-4`, which the tracked family bound (`famB_ofT354`) reaches, and
the constants `constsT354 = (C1, s1, C2, s2, H0, nyMin) = (40, 0.1, 3.7e4, 0.015, 40, 41)` of the 2D lemma `h2d_T354`.
The block types are the seven types of width 2 (`HtypeK 2`, `HstatK 2`).

* `S3Fam.theoremB_T354`, `S3Fam.threshold_T354`: Theorem B and the square-code threshold for every family with `D = 6`
  and `L ≥ 2`, from the solver weight bounds, `Hcov` and `HstatK 2 qs 3.54e-4`.
* `theoremB_q104_T354`, `threshold_q104_T354`: for the stage-1 program with V6, `Hcov`, `D = 6`, `L ≥ 2` and
  `HstatK 2 0.104 3.54e-4`, for every `q ≤ 0.104`, `W ≥ 1`, `H ≥ 41 L`:
  `P_ML,q(fail; W, H) ≤ 40 n_x e^{-0.1 (n_y - 40)} + 3.7·10⁴ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
  `n_y = ⌊H/L⌋`; and the threshold along square codes. The later stages use a minimum-weight solver with unit weights.
-/

open Filter Topology Finset Classical

namespace QECML

namespace S3Fam

variable (fam : S3Fam)

/-- **Theorem B for the seven types of width 2 at `ε = 3.54e-4`** (`D = 6`, `L ≥ 2`): the solver weight bounds, `Hcov`
and `HstatK 2 qs 3.54e-4` give, for every `q ≤ qs ≤ 1/2`, `W ≥ 1` and `H ≥ 41 L`, the bound `constsT354` at
`(max(6, ⌈W/L⌉), ⌊H/L⌋)`. -/
theorem theoremB_T354 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3.54e-4)
    {q : ℝ} (hq : q ≤ qs) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * fam.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ constsT354.eval (nxOfN 6 fam.L W) (nyOf fam.L H) :=
  fam.theoremB_of_hypsK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsT354 hqs0 hqs
    (by norm_num [constsT354]) (fam.h2d_T354 hD hL2 Z hw0 hwb hwh hqs0 (by linarith))
    (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs) hstat hq hW hH

/-- **Threshold for the seven types of width 2 at `ε = 3.54e-4`**: under the hypotheses of `theoremB_T354`, for every
`q ∈ [0, qs]` the ML failure probability of the square planar code of side `H` tends to `0`. -/
theorem threshold_T354 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3.54e-4)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ qs) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  fam.pML_square_tendsto_zeroK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsT354
    (by norm_num [constsT354]) (by norm_num [constsT354]) (by norm_num [constsT354]) (by norm_num [constsT354]) hqs0 hqs
    (by norm_num [constsT354]) (fam.h2d_T354 hD hL2 Z hw0 hwb hwh hqs0 (by linarith))
    (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs) hstat hq0 hq

end S3Fam

/-- **The bound at q = 0.104 for the stage-1 program**: V6, `Hcov`, `D = 4 + ⌊2R/L⌋ = 6`, `L ≥ 2` and
`HstatK 2 0.104 3.54e-4` give, for every `q ≤ 0.104`, `W ≥ 1`, `H ≥ 41 L`:
`P_ML,q(fail; W, H) ≤ 40 n_x e^{-0.1 (n_y - 40)} + 3.7·10⁴ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
`n_y = ⌊H/L⌋`. -/
theorem theoremB_q104_T354 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.104 3.54e-4)
    {q : ℝ} (hq : q ≤ 0.104) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      40 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        3.7e4 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  (sp.toFam hV6).theoremB_T354 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq hW hH

/-- **The threshold at q = 0.104 for the stage-1 program** (square codes): under the hypotheses of
`theoremB_q104_T354`, for every `q ∈ [0, 0.104]` the ML failure probability tends to `0`. -/
theorem threshold_q104_T354 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.104 3.54e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.104) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  (sp.toFam hV6).threshold_T354 hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    (fun _ _ _ _ _ => zero_le_one)
    (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
    (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩) hcov
    (by norm_num) (by norm_num) hstat hq0 hq

end QECML
