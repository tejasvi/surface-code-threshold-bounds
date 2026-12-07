import QECML.TwoD.STH2D
import QECML.TwoD.STFamI

/-!
# Stacked T2*: the bound and the threshold at `q = 0.105`

The kernel's untracked checks (`STk.allU`) and the stacked family bound with the kernel-checked tables (`famBST_I`)
discharge the hypotheses of `theoremB_q105_STh` and `threshold_q105_STh`: for the stage-1 program with V6, `Hcov`,
`D = 6`, `L ≥ 2` and `HstatKCol 2 0.105 (869/181) 3.62e-4` (the bulk reference block bad with probability at most
`3.62e-4`, the six edge reference blocks at most `1.738e-3`), for every `q ≤ 0.105`, `W ≥ 1`, `H ≥ 41 L`:
`P_ML,q(fail; W, H) ≤ 59 n_x e^{-0.1 (n_y - 40)} + 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
`n_y = ⌊H/L⌋`; and the threshold along square codes.
-/

open Filter Topology

namespace QECML

/-- **The bound at q = 0.105 with the edge columns at 869/181 times the bulk level** (stacked T2*). -/
theorem theoremB_q105_ST (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 (869/181) 3.62e-4)
    {q : ℝ} (hq : q ≤ 0.105) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      59 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        1.34e5 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  theoremB_q105_STh sp hV6 hD hL2 STk.allU (fun _ hG => S3Geom.famBST_I hG) hcov hstat hq hW hH

/-- **The threshold at q = 0.105 with the edge columns at 869/181 times the bulk level** (stacked T2*, square codes):
under the hypotheses of `theoremB_q105_ST`, for every `q ∈ [0, 0.105]` the ML failure probability tends to `0`. -/
theorem threshold_q105_ST (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 (869/181) 3.62e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  threshold_q105_STh sp hV6 hD hL2 STk.allU (fun _ hG => S3Geom.famBST_I hG) hcov hstat hq0 hq

end QECML
