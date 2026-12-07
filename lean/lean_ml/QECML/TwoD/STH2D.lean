import QECML.TwoD.STFinal
import QECML.TwoD.STT1
import QECML.TwoD.T2ColH2D

/-!
# Stacked T2*: the 2D lemma, Theorem B and the threshold at `q = 0.105`

With the edge columns of each side (`x < 3`, `x ≥ n - 3`) at `κ_e ε_b`, `κ_e = 869/181`, and the bulk at `ε_b = 3.62e-4`,
given the kernel's untracked checks (`KU`) and the stacked family bound on every code with `D = 6` (`hFB`; supplied by
`famBST_I` of `STFamI` in `STQ105`):

* `h2dCol_ST`: the 2D lemma with per-block levels (`H2DCol` of `T2ColH2D`) at `κ_e = 869/181`, `ε_b = 3.62e-4` with the
  constants `constsST = (C1, s1, C2, s2, H0, nyMin) = (59, 0.1, 1.34·10⁵, 0.015, 40, 41)`, from the T1 count of `STT1`
  and the T2 count of `STFinal`.
* `theoremB_q105_STh`, `threshold_q105_STh`: for the stage-1 program with V6, `Hcov`, `D = 6`, `L ≥ 2` and
  `HstatKCol 2 0.105 (869/181) 3.62e-4`, for every `q ≤ 0.105`, `W ≥ 1`, `H ≥ 41 L`:
  `P_ML,q(fail; W, H) ≤ 59 n_x e^{-0.1 (n_y - 40)} + 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`, and the threshold along square
  codes.

Generated from `T2ColH2D.lean`.
-/

open Filter Topology Finset Classical

namespace QECML

/-- The constants of the bound proved with the edge columns at `(869/181) ε_b`, `ε_b = 3.62e-4`. -/
noncomputable def constsST : BoundConsts := ⟨59, 0.1, 1.34e5, 0.015, 40, 41⟩

namespace S3Fam

variable (fam : S3Fam)

/-- **The 2D lemma at `κ_e = 869/181`, `ε_b = 3.62e-4`** (`D = 6`, `L ≥ 2`), with the constants `constsST`. -/
theorem h2dCol_ST (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (hU : S3Geom.KU) (hFB : ∀ G : S3Geom, G.D = 6 → S3Geom.FamBST G (G.epsB (869/181) 3.62e-4) (S3Geom.FcST G))
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : fam.H2DCol (fam.S3decFam 5 16 Z) constsST q (869/181) 3.62e-4 := by
  have hcH : 2 * 1.02 / (0.98 * (fam.L : ℝ)) ≤ 1.05 := by
    have hL : (2 : ℝ) ≤ fam.L := by exact_mod_cast hL2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcount2 : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : constsST.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).t2CountCol 5 16 (1.02 / 0.98) (2 * 1.02 / (0.98 * fam.L))
        ((fam.geom nx ny (by omega) hny1).epsB (869/181) 3.62e-4) ≤
        constsST.C2 * nx * Real.exp (-constsST.s2 * ((ny : ℝ) - constsST.H0)) := by
    intro nx ny hnx hny hny1
    have h := (fam.geom nx ny (by omega) hny1).t2CountCol_leST hD hU (hFB _ hD) (κ := 1.02 / 0.98)
      (cH := 2 * 1.02 / (0.98 * fam.L)) (by norm_num) (by norm_num) hcH
    simpa [constsST] using h
  have hT2ev := fam.h2dT2evCol_of_count 5 16 Z (1.02 / 0.98) (2 * 1.02 / (0.98 * fam.L)) constsST hq0 hq1
    (fam.t2SkelExists constsST (by norm_num) hD.le (by norm_num) Z (wmin := 0.98) (wmax := 1.02) (wh := 1.02)
      (by norm_num) (by norm_num) (by norm_num) hw0
      (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).1) (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).2)
      (fun nx ny hnx hny x => (hwh nx ny hnx hny x).1) (fun nx ny hnx hny x => (hwh nx ny hnx hny x).2))
    hcount2
  have hT2 := fam.h2dT2Col_of_T2ev (by norm_num) Z constsST hq0 hq1 hT2ev
  have hcount1 : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : constsST.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).routeCountCol 5 16 ((fam.geom nx ny (by omega) hny1).epsB (869/181) 3.62e-4) ≤
        constsST.C1 * nx * Real.exp (-constsST.s1 * ((ny : ℝ) - constsST.H0)) := by
    intro nx ny hnx hny hny1
    have h := (fam.geom nx ny (by omega) hny1).routeCountCol_leST hD
    have hx : 0 ≤ Real.exp (-0.1 * ((ny : ℝ) - 40)) := (Real.exp_pos _).le
    have hn : (0 : ℝ) ≤ nx := Nat.cast_nonneg _
    simp only [constsST]
    show _ ≤ 59 * (nx : ℝ) * Real.exp (-0.1 * ((ny : ℝ) - 40))
    have h' : ((fam.geom nx ny (by omega) hny1).nx : ℝ) = nx := rfl
    have h'' : ((fam.geom nx ny (by omega) hny1).ny : ℝ) = ny := rfl
    rw [h', h''] at h
    have hc : (nx : ℝ) * 10 * 5.851 ≤ 59 * nx := by nlinarith
    calc _ ≤ (nx : ℝ) * 10 * 5.851 * Real.exp (-0.1 * ((ny : ℝ) - 40)) := h
      _ ≤ 59 * (nx : ℝ) * Real.exp (-0.1 * ((ny : ℝ) - 40)) := mul_le_mul_of_nonneg_right hc hx
  have hT1 := fam.h2dT1Col_of_routes 5 16 constsST hq0 hq1 (fam.kc_le_hs_of_D (a0 := 5) hD.le (by norm_num))
    (fam.t1RouteExists constsST (by norm_num) hD.le (by norm_num)) hcount1
  exact fam.h2dCol_of_split 5 16 Z constsST hq0 hq1 hT1 hT2

end S3Fam

/-- **The bound at q = 0.105 with the edge columns at 869/181 times the bulk level**: for the stage-1 program, V6,
`Hcov`, `D = 4 + ⌊2R/L⌋ = 6`, `L ≥ 2` and `HstatKCol 2 0.105 (869/181) 3.62e-4` (the bulk reference block bad with
probability at most `3.62e-4`, the six edge reference blocks at most `1.738e-3`) give, for every `q ≤ 0.105`, `W ≥ 1`,
`H ≥ 41 L`: `P_ML,q(fail; W, H) ≤ 59 n_x e^{-0.1 (n_y - 40)} + 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`,
`n_x = max(6, ⌈W/L⌉)`, `n_y = ⌊H/L⌋`. -/
theorem theoremB_q105_STh (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hU : S3Geom.KU) (hFB : ∀ G : S3Geom, G.D = 6 → S3Geom.FamBST G (G.epsB (869/181) 3.62e-4) (S3Geom.FcST G))
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 (869/181) 3.62e-4)
    {q : ℝ} (hq : q ≤ 0.105) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      59 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        1.34e5 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  (sp.toFam hV6).theoremB_of_hypsKCol 6 le_rfl (S3Fam.S3decFam _ 5 16 fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    constsST (by norm_num) (by norm_num) (by norm_num [constsST])
    ((sp.toFam hV6).h2dCol_ST hD hL2 hU hFB (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
      (fun _ _ _ _ _ => zero_le_one)
      (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (by norm_num) (by norm_num))
    ((sp.toFam hV6).htype_of_hcovK 2 ((sp.toFam hV6).kc_eq_two_of_D hD) hcov 0.105) hstat hq hW hH

/-- **The threshold at q = 0.105 with the edge columns at 869/181 times the bulk level** (square codes): under the
hypotheses of `theoremB_q105_STh`, for every `q ∈ [0, 0.105]` the ML failure probability tends to `0`. -/
theorem threshold_q105_STh (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hU : S3Geom.KU) (hFB : ∀ G : S3Geom, G.D = 6 → S3Geom.FamBST G (G.epsB (869/181) 3.62e-4) (S3Geom.FcST G))
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 (869/181) 3.62e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  (sp.toFam hV6).pML_square_tendsto_zeroKCol 6 le_rfl
    (S3Fam.S3decFam _ 5 16 fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1) constsST
    (by norm_num [constsST]) (by norm_num [constsST]) (by norm_num [constsST]) (by norm_num [constsST])
    (by norm_num) (by norm_num) (by norm_num [constsST])
    ((sp.toFam hV6).h2dCol_ST hD hL2 hU hFB (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
      (fun _ _ _ _ _ => zero_le_one)
      (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (by norm_num) (by norm_num))
    ((sp.toFam hV6).htype_of_hcovK 2 ((sp.toFam hV6).kc_eq_two_of_D hD) hcov 0.105) hstat hq0 hq

end QECML
