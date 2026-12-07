import QECML.TwoD.STQ105

/-!
# Stacked T2*: the bound and the threshold at `q = 0.105` with the edge columns at `κ_e = 4.8`

The stacked instance of `STQ105` is built with the edge level rounded up to `1.738e-3 = (869/181) · 3.62e-4`: the
kernel's levels are integers `· 10⁻⁶` (`STk.epsN` is `1738` in the three columns at each side and `362` in the bulk),
and `4.8 · 362 = 1737.6` is not one. `HstatKCol` bounds each edge reference block by `κ_e ε_b` and the bulk reference
block by `ε_b`, so it is monotone in `κ_e` (`S3Fam.HstatKCol_mono_kappa`), and `4.8 ≤ 869/181`. Hence
`HstatKCol 2 0.105 4.8 3.62e-4` (the bulk reference block bad with probability at most `3.62e-4`, the six edge
reference blocks at most `1.7376e-3`) gives, for the stage-1 program with V6, `Hcov`, `D = 6`, `L ≥ 2`, for every
`q ≤ 0.105`, `W ≥ 1`, `H ≥ 41 L`:
`P_ML,q(fail; W, H) ≤ 59 n_x e^{-0.1 (n_y - 40)} + 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
`n_y = ⌊H/L⌋` (`theoremB_q105_M3c`); and the threshold along square codes (`threshold_q105_M3c`).
-/

open Filter Topology

namespace QECML

namespace S3Fam

/-- `HstatKCol` is monotone in the edge factor `κ_e` when `ε_b ≥ 0`: it bounds each edge reference block by `κ_e ε_b`
and the bulk reference block by `ε_b`. -/
theorem HstatKCol_mono_kappa (fam : S3Fam) {K : ℕ} {q κe κe' εb : ℝ} (hεb : 0 ≤ εb) (hκ : κe ≤ κe')
    (h : fam.HstatKCol K q κe εb) : fam.HstatKCol K q κe' εb := by
  intro t
  refine (h t).trans ?_
  split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_right hκ hεb

end S3Fam

/-- **The bound at q = 0.105 with the edge columns at `κ_e = 4.8`** (stacked T2*). -/
theorem theoremB_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 4.8 3.62e-4)
    {q : ℝ} (hq : q ≤ 0.105) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      59 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        1.34e5 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  theoremB_q105_ST sp hV6 hD hL2 hcov
    ((sp.toFam hV6).HstatKCol_mono_kappa (by norm_num) (by norm_num) hstat) hq hW hH

/-- **The threshold at q = 0.105 with the edge columns at `κ_e = 4.8`** (stacked T2*, square codes): under the
hypotheses of `theoremB_q105_M3c`, for every `q ∈ [0, 0.105]` the ML failure probability tends to `0`. -/
theorem threshold_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 4.8 3.62e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  threshold_q105_ST sp hV6 hD hL2 hcov
    ((sp.toFam hV6).HstatKCol_mono_kappa (by norm_num) (by norm_num) hstat) hq0 hq

end QECML
