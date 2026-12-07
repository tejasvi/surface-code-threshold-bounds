import QECML.TwoD.CertObservedQ105
import QECML.TwoD.ThresholdWidthQ102

/-!
# The bound at q = 0.105 (κ_e = 4.8) along subexponentially growing widths

`QECML.TwoD.ThresholdWidthQ104TE` for the constants `(59, 0.1, 1.34e5, 0.015, 40)` of `theoremB_q105_M3c` (the stacked
T2* bound with the edge columns at `κ_e = 4.8`). The slower rate `0.015` gives the eventual bound `e^{-H/(200 L)}`
(`e^{-H/130000}` for `L = 650`).

* `pMLPlanar_tendsto_zero_of_conclQ105M3c`, `pMLPlanar_exp_decay_of_conclQ105M3c`: given `TheoremQ105M3cConcl L`
  (`L ≥ 1`), for `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W`, at every `q ∈ [0, 0.105]` the ML failure probability tends
  to `0`, and eventually it is at most `e^{-H/(200 L)}`.
* `pMLPlanar_tendsto_zero_subexp_q105_M3c`, `pMLPlanar_exp_decay_subexp_q105_M3c`, `pMLPlanar_tendsto_zero_poly_q105_M3c`:
  the same from the hypotheses of `theoremB_q105_M3c` (`HstatKCol 2 0.105 4.8 3.62e-4`).
* `ThresholdWidthConclQ105M3c`, `thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl`: the threshold conclusion for all
  such widths, and its derivation from the bound.
* `threshold_q105_M3c_width_general_certified_useq`, `threshold_q105_M3c_width_certified`,
  `threshold_q105_M3c_width_certified_obs`: the threshold along widths, certified in the union form with inactive looks
  (parameters as in `theoremB_certified_q105_M3c_useq`), under the registered design (`theoremB_certified_q105_M3c`) and
  with the observed counts (`theoremB_certified_q105_M3c_obs`): the conclusion holds, or the design accepts with
  probability at most the union bound (`10⁻⁹` for the registered design, the observed outcome lying in the acceptance
  event).
-/

open Filter Topology Finset Classical

namespace QECML

/-- **The threshold for subexponentially growing widths**, given the conclusion of `theoremB_q105_M3c` for block side
`L ≥ 1`. -/
theorem pMLPlanar_tendsto_zero_of_conclQ105M3c {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ105M3cConcl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  have tW := subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc
  have hup := (tW.const_mul (59 * Real.exp ((40 + 1) * 0.1))).add
    (tW.const_mul (1.34e5 * Real.exp ((40 + 1) * 0.015)))
  simp only [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun H => pMLPlanar_nonneg _ _ hq0 (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (41 * L)] with H hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 59 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 1.34e5 0.015 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have hHn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have huH : (0 : ℝ) ≤ 1 / (L : ℝ) * H := mul_nonneg hu0.le hHn
  have hx0 : (0 : ℝ) ≤ ((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) := by
    positivity
  have e1 : Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : Real.exp (-((0.015 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left e1
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 59 * Real.exp ((40 + 1) * 0.1)) hx0)
  have m2 := mul_le_mul_of_nonneg_left e2
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 1.34e5 * Real.exp ((40 + 1) * 0.015)) hx0)
  simp only [mul_one] at m1 m2
  linarith

/-- **Exponential decay for subexponentially growing widths**, given the conclusion of `theoremB_q105_M3c` for block
side `L ≥ 1`: eventually `P_ML ≤ e^{-H/(200 L)}`. -/
theorem pMLPlanar_exp_decay_of_conclQ105M3c {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ105M3cConcl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.105) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  set K : ℝ := 59 * Real.exp ((40 + 1) * 0.1) + 1.34e5 * Real.exp ((40 + 1) * 0.015) with hK
  have hK0 : 0 ≤ K := by positivity
  have tW := (subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have tK0 := (tendsto_exp_neg_mul_nat hc).const_mul K
  rw [mul_zero] at tK0
  have tK := tK0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [tW, tK, eventually_ge_atTop (41 * L)] with H hx hk hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 59 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 1.34e5 0.015 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have hHn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have huH : (0 : ℝ) ≤ 1 / (L : ℝ) * H := mul_nonneg hu0.le hHn
  have hx0 : (0 : ℝ) ≤ ((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) := by
    positivity
  -- both exponential factors are at most e^{-(2/200) H / L}
  have e1 : Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-((0.015 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have m1 : 59 * Real.exp ((40 + 1) * 0.1) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      59 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 59 * Real.exp ((40 + 1) * 0.1) * 1 * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
          gcongr
      _ = _ := by ring
  have m2 : 1.34e5 * Real.exp ((40 + 1) * 0.015) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.015 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      1.34e5 * Real.exp ((40 + 1) * 0.015) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 1.34e5 * Real.exp ((40 + 1) * 0.015) * 1 * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
          gcongr
      _ = _ := by ring
  -- K e^{-(2/200) H/L} = (K e^{-(1/200) H/L}) e^{-H/(200 L)} ≤ e^{-H/(200 L)}
  have hsplit : Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) =
      Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) * Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have E1 := Real.exp_pos (-(1 / (200 * (L : ℝ)) * (H : ℝ)))
  have hfin : K * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) ≤
      Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ))) := by
    rw [hsplit, ← mul_assoc]
    calc K * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) * Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ)))
        ≤ 1 * Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ))) := mul_le_mul_of_nonneg_right hk E1.le
      _ = _ := one_mul _
  have hKe : K * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) =
      59 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) +
        1.34e5 * Real.exp ((40 + 1) * 0.015) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    rw [hK]
    ring
  linarith

/-- **The threshold at q = 0.105 for subexponentially growing widths**, from the hypotheses of
`theoremB_q105_M3c`. -/
theorem pMLPlanar_tendsto_zero_subexp_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 4.8 3.62e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_of_conclQ105M3c (by omega)
    (fun _q hq _W _H hW hH => theoremB_q105_M3c sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq0 hq

/-- **Exponential decay at q = 0.105 for subexponentially growing widths**, from the hypotheses of
`theoremB_q105_M3c`: eventually `P_ML ≤ e^{-H/(200 L)}`. -/
theorem pMLPlanar_exp_decay_subexp_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 4.8 3.62e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.105) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (sp.L : ℝ)) * (H : ℝ))) :=
  pMLPlanar_exp_decay_of_conclQ105M3c (by omega)
    (fun _q hq _W _H hW hH => theoremB_q105_M3c sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq

/-- **The threshold at q = 0.105 for widths bounded by a polynomial**, from the hypotheses of
`theoremB_q105_M3c`. -/
theorem pMLPlanar_tendsto_zero_poly_q105_M3c (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.105 4.8 3.62e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (a b k : ℕ) (hWp : ∀ H, W H ≤ a * H ^ k + b) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.105) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_subexp_q105_M3c sp hV6 hD hL2 hcov hstat hW1 (subExp_of_le_poly a b k hWp) hq0 hq

/-- The threshold conclusion at q = 0.105 (κ_e = 4.8) for block side `L`, along widths: for every `W : ℕ → ℕ` with `W ≥ 1`
and `SubExp W` and every `q ∈ [0, 0.105]`, the ML failure probability tends to `0` and is eventually at most
`e^{-H/(200 L)}`. -/
def ThresholdWidthConclQ105M3c (L : ℕ) : Prop :=
  ∀ W : ℕ → ℕ, (∀ H, 1 ≤ W H) → SubExp W → ∀ q : ℝ, 0 ≤ q → q ≤ 0.105 →
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) ∧
      ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ)))

theorem thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ105M3cConcl L) :
    ThresholdWidthConclQ105M3c L :=
  fun _W hW1 hWs _q hq0 hq =>
    ⟨pMLPlanar_tendsto_zero_of_conclQ105M3c hL hB hW1 hWs hq0 hq, pMLPlanar_exp_decay_of_conclQ105M3c hL hB hW1 hWs hq⟩

/-- **The threshold at q = 0.105 (κ_e = 4.8) along subexponential widths, certified in the union form with inactive looks**:
with the parameters of `theoremB_certified_q105_M3c_useq`, either `ThresholdWidthConclQ105M3c L` holds or the design
accepts with probability at most `β`. -/
theorem threshold_q105_M3c_width_general_certified_useq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (act : Fin 7 → J → Bool)
    (hk : ∀ t j, k t j < n t j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, (if act t j = true then binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 4.8 3.62e-4 t)
      else 0) ≤ β) :
    ThresholdWidthConclQ105M3c sp.L ∨
      (∑ ω, if (∀ t, ∃ j, act t j = true ∧ Kc t j ω ≤ k t j) then P ω else 0) ≤ β :=
  (theoremB_certified_q105_M3c_useq sp hV6 hD hL2 hcov P hP n k act hk Kc hlaw hU).imp
    (thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl (by omega)) id

/-- **The threshold at q = 0.105 (κ_e = 4.8) along subexponential widths, certified under the registered design**: with the
hypotheses of `theoremB_certified_q105_M3c`, either `ThresholdWidthConclQ105M3c L` holds or the design accepts with
probability at most `10⁻⁹`. -/
theorem threshold_q105_M3c_width_certified (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m)) :
    ThresholdWidthConclQ105M3c sp.L ∨
      (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9 :=
  (theoremB_certified_q105_M3c sp hV6 hD hL2 hcov P hP Kc hlaw).imp
    (thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl (by omega)) id

/-- **The threshold at q = 0.105 (κ_e = 4.8) along subexponential widths, certified, instantiated with the observed
counts**: with the hypotheses of `theoremB_certified_q105_M3c_obs`, either `ThresholdWidthConclQ105M3c L` holds, or the
observed outcome `ω₀` lies in the acceptance event and that event has probability at most `10⁻⁹`. -/
theorem threshold_q105_M3c_width_certified_obs (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (Kc : Fin 7 → Fin 3 → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((looksQ105 t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (looksQ105 t j - m))
    (ω₀ : Ω) (hobs : ∀ t, Kc t (obsLookQ105 t) ω₀ = obsKQ105 t) :
    ThresholdWidthConclQ105M3c sp.L ∨ ((∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω₀ ≤ cutsQ105 t j) ∧
      (∑ ω, if (∀ t, ∃ j, actQ105 t j = true ∧ Kc t j ω ≤ cutsQ105 t j) then P ω else 0) ≤ 1e-9) :=
  (theoremB_certified_q105_M3c_obs sp hV6 hD hL2 hcov P hP Kc hlaw ω₀ hobs).imp
    (thresholdWidthConclQ105M3c_of_theoremQ105M3cConcl (by omega)) id

end QECML
