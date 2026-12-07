import QECML.TwoD.HeadlineK2
import QECML.TwoD.RouteNumT354
import QECML.TwoD.T2FinalT354
import QECML.TwoD.T2TrackF354

/-!
# The 2D lemma at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`

`QECML.TwoD.HeadlineK2` at `ε = 3.54e-4` with the T2 rate `0.015`. The constants
`constsT354 = (C1, s1, C2, s2, H0, nyMin) = (40, 0.1, 3.7e4, 0.015, 40, 41)`:

* T1 (`h2dT1count_T354`, module `RouteNumT354`): `routeCount ≤ 40 n_x e^{-0.1 (n_y - 40)}`;
* T2 (`h2dT2count_T354`): `t2Count ≤ 3.7·10⁴ n_x e^{-0.015 (n_y - 40)}`, from `t2Count_leT354` and the family bound
  `famB_ofT354`, at metric ratio `κ ≤ 1.05` and boundary constant `cH ≤ 1.05`.

`h2d_T354`: for every family with `D = 6` and `L ≥ 2`, every solver with bulk weights in `[0.98, 1.02]` and half-edge
weights in `[0, 1.02]`, and every `q ∈ [0, 1]`, the 2D lemma `H2D` holds for the stage-1 decoder at `(5, 16)` with
`constsT354` and `ε = 3.54e-4`.
-/

namespace QECML

namespace S3Fam

variable (fam : S3Fam)

/-- **The T2 counting bound at `(6, 5, 16)`, `ε = 3.54e-4`, rate `0.015`.** -/
theorem h2dT2count_T354 (hD : 4 + 2 * fam.R / fam.L = 6) {κ cH : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.05)
    (hcH : cH ≤ 1.05) : fam.H2D_T2count 5 16 κ cH constsT354 3.54e-4 := by
  intro nx ny hnx hny hny1
  exact (fam.geom nx ny (by omega) hny1).t2Count_leT354 hD (S3Geom.famB_ofT354 hD) hκ0 hκ hcH

/-- **The 2D lemma at `(6, 5, 16)`, `ε = 3.54e-4`**, with the constants `constsT354`. -/
theorem h2d_T354 (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : fam.H2D (fam.S3decFam 5 16 Z) constsT354 q 3.54e-4 := by
  have hcH : 2 * 1.02 / (0.98 * (fam.L : ℝ)) ≤ 1.05 := by
    have hL : (2 : ℝ) ≤ fam.L := by exact_mod_cast hL2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcount := fam.h2dT2count_T354 hD (κ := 1.02 / 0.98) (cH := 2 * 1.02 / (0.98 * fam.L))
    (by norm_num) (by norm_num) hcH
  have hT2ev := fam.h2dT2ev_of_T2count constsT354 (by norm_num) hD.le (by norm_num) Z
    (wmin := 0.98) (wmax := 1.02) (wh := 1.02) (by norm_num) (by norm_num) (by norm_num) hw0
    (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).1) (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).2)
    (fun nx ny hnx hny x => (hwh nx ny hnx hny x).1) (fun nx ny hnx hny x => (hwh nx ny hnx hny x).2)
    hq0 hq1 hcount
  have hT2 := fam.h2dT2_of_T2ev (by norm_num) Z constsT354 hq0 hq1 hT2ev
  have hT1 := fam.h2dT1_of_routes 5 16 constsT354 hq0 hq1 (fam.kc_le_hs_of_D (a0 := 5) hD.le (by norm_num))
    (fam.t1RouteExists constsT354 (by norm_num) hD.le (by norm_num)) (fam.h2dT1count_T354 hD)
  exact fam.h2d_of_split 5 16 Z constsT354 hq0 hq1 hT1 hT2

end S3Fam

end QECML
