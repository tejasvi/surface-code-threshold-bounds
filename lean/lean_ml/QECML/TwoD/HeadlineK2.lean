import QECML.S3.TypeFromCovK
import QECML.S3.ThresholdK
import QECML.TwoD.HeadlineCount
import QECML.TwoD.RouteNumK2
import QECML.TwoD.T2FinalK2
import QECML.TwoD.T2EncK2

/-!
# The 2D lemma at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`

The parameters of the q = 0.102 certificate: clipped depth `R / L + 1 = 2` (types of width `K = 2`),
`D = 4 + ⌊2R/L⌋ = 6`, block walks with `(a0, a1) = (5, 16)`, `ε = 3e-4`, and the constants
`constsK2 = (C1, s1, C2, s2, H0, nyMin) = (35, 0.1, 2.5e4, 0.02, 40, 41)`:

* T1 (`h2dT1count_K2`, module `RouteNumK2`): `routeCount ≤ 35 n_x e^{-0.1 (n_y - 40)}`;
* T2 (`h2dT2count_K2`): `t2Count ≤ 2.5·10⁴ n_x e^{-0.02 (n_y - 40)}`, from `t2Count_leK2` and the family bound
  `famB_ofK2`, at metric ratio `κ ≤ 1.05` and boundary constant `cH ≤ 1.05`.

`h2d_K2`: for every family with `D = 6` and `L ≥ 2`, every solver with bulk weights in `[0.98, 1.02]` and half-edge
weights in `[0, 1.02]`, and every `q ∈ [0, 1]`, the 2D lemma `H2D` holds for the stage-1 decoder at `(5, 16)` with
`constsK2` and `ε = 3e-4`.

`theoremB_K2`: Theorem B for the seven types of width 2. At `D = 6` the clipped depth is `2` (`kc_eq_two_of_D`), the
types come from `Hcov` by `htype_of_hcovK 2` (module `TypeFromCovK`), and `theoremB_of_hypsK 2` (module `TypesK`)
combines them with `h2d_K2`. The statistical input `HstatK 2 qs 3e-4` stays a hypothesis. `threshold_K2`: under the same
hypotheses the ML failure probability of the square planar codes tends to `0` at every `q ∈ [0, qs]`.
-/

open Filter Topology

namespace QECML

namespace S3Fam

variable (fam : S3Fam)

/-- **The T2 counting bound at `(6, 5, 16)`, `ε = 3e-4`.** -/
theorem h2dT2count_K2 (hD : 4 + 2 * fam.R / fam.L = 6) {κ cH : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.05)
    (hcH : cH ≤ 1.05) : fam.H2D_T2count 5 16 κ cH constsK2 3e-4 := by
  intro nx ny hnx hny hny1
  exact (fam.geom nx ny (by omega) hny1).t2Count_leK2 hD (S3Geom.famB_ofK2 hD) hκ0 hκ hcH

/-- **The 2D lemma at `(6, 5, 16)`, `ε = 3e-4`**, with the constants `constsK2`. -/
theorem h2d_K2 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : fam.H2D (fam.S3decFam 5 16 Z) constsK2 q 3e-4 := by
  have hcH : 2 * 1.02 / (0.98 * (fam.L : ℝ)) ≤ 1.05 := by
    have hL : (2 : ℝ) ≤ fam.L := by exact_mod_cast hL2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcount := fam.h2dT2count_K2 hD (κ := 1.02 / 0.98) (cH := 2 * 1.02 / (0.98 * fam.L))
    (by norm_num) (by norm_num) hcH
  have hT2ev := fam.h2dT2ev_of_T2count constsK2 (by norm_num) hD.le (by norm_num) Z
    (wmin := 0.98) (wmax := 1.02) (wh := 1.02) (by norm_num) (by norm_num) (by norm_num) hw0
    (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).1) (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).2)
    (fun nx ny hnx hny x => (hwh nx ny hnx hny x).1) (fun nx ny hnx hny x => (hwh nx ny hnx hny x).2)
    hq0 hq1 hcount
  have hT2 := fam.h2dT2_of_T2ev (by norm_num) Z constsK2 hq0 hq1 hT2ev
  have hT1 := fam.h2dT1_of_routes 5 16 constsK2 hq0 hq1 (fam.kc_le_hs_of_D (a0 := 5) hD.le (by norm_num))
    (fam.t1RouteExists constsK2 (by norm_num) hD.le (by norm_num)) (fam.h2dT1count_K2 hD)
  exact fam.h2d_of_split 5 16 Z constsK2 hq0 hq1 hT1 hT2

/-- At `D = 6` the clipped depth is `2`: `⌊2R/L⌋ = 2` gives `L ≤ R < 2L`. -/
theorem kc_eq_two_of_D (hD : 4 + 2 * fam.R / fam.L = 6) : fam.R / fam.L + 1 = 2 := by
  have hL := fam.hL
  have e := Nat.div_add_mod (2 * fam.R) fam.L
  have m := Nat.mod_lt (2 * fam.R) (show 0 < fam.L by omega)
  generalize 2 * fam.R / fam.L = a at hD e
  generalize 2 * fam.R % fam.L = b at e m
  have ha : a = 2 := by omega
  subst ha
  have h1 : fam.R / fam.L = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h1]

/-- **Theorem B for the seven types of width 2** (`D = 6`, `L ≥ 2`; then `R / L + 1 = 2`). The solver weight bounds,
`Hcov` and `HstatK 2 qs 3e-4` imply, for every `q ≤ qs ≤ 1/2`, `W ≥ 1`, `H ≥ 41 L`,
`P_ML,q(fail; W, H) ≤ 35 n_x e^{-0.1 (n_y - 40)} + 2.5·10⁴ n_x e^{-0.02 (n_y - 40)}` with `n_x = max 6 ⌈W/L⌉`,
`n_y = ⌊H/L⌋`. -/
theorem theoremB_K2 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3e-4)
    {q : ℝ} (hq : q ≤ qs) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * fam.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ constsK2.eval (nxOfN 6 fam.L W) (nyOf fam.L H) :=
  fam.theoremB_of_hypsK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsK2 hqs0 hqs
    (by norm_num [constsK2])
    (fam.h2d_K2 hD hL2 Z hw0 hwb hwh hqs0 (by linarith)) (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs)
    hstat hq hW hH

/-- **Threshold for the seven types of width 2**: under the hypotheses of `theoremB_K2`, for every `q ∈ [0, qs]` the
ML failure probability of the square planar code of side `H` (distance `H + 1`) tends to `0` as `H → ∞`. -/
theorem threshold_K2 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    (hcov : fam.Hcov) {qs : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hstat : fam.HstatK 2 qs 3e-4)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ qs) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  fam.pML_square_tendsto_zeroK 2 6 (by norm_num) (by norm_num) (fam.S3decFam 5 16 Z) constsK2
    (by norm_num [constsK2]) (by norm_num [constsK2]) (by norm_num [constsK2]) (by norm_num [constsK2]) hqs0 hqs
    (by norm_num [constsK2]) (fam.h2d_K2 hD hL2 Z hw0 hwb hwh hqs0 (by linarith))
    (fam.htype_of_hcovK 2 (fam.kc_eq_two_of_D hD) hcov qs) hstat hq0 hq

end S3Fam

end QECML
