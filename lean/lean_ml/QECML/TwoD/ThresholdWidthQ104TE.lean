import QECML.TwoD.CertQ104TE
import QECML.TwoD.ThresholdWidthQ102

/-!
# The bound at q = 0.104 with per-type levels along subexponentially growing widths

`QECML.TwoD.ThresholdWidthQ103` for the constants `(40, 0.1, 4.09e4, 0.015, 40)` of `theoremB_q104_TE`. The slower
rate `0.015` gives the eventual bound `e^{-H/(200 L)}` (`e^{-H/70400}` for `L = 352`).

* `pMLPlanar_tendsto_zero_of_conclQ104TE`, `pMLPlanar_exp_decay_of_conclQ104TE`: given `TheoremQ104TEConcl L`
  (`L ≥ 1`), for `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W`, at every `q ∈ [0, 0.104]` the ML failure probability tends
  to `0`, and eventually it is at most `e^{-H/(200 L)}`.
* `pMLPlanar_tendsto_zero_subexp_q104_TE`, `pMLPlanar_exp_decay_subexp_q104_TE`, `pMLPlanar_tendsto_zero_poly_q104_TE`:
  the same from the hypotheses of `theoremB_q104_TE`.
* `ThresholdConclQ104TE`, `threshold_q104_TE_general_certified_seq`: the threshold conclusion for all such widths,
  certified under a sequential design (parameters as in `theoremB_certified_q104_TE_seq`).
-/

open Filter Topology Finset Classical

namespace QECML

/-- **The threshold for subexponentially growing widths**, given the conclusion of `theoremB_q104_TE` for block side
`L ≥ 1`. -/
theorem pMLPlanar_tendsto_zero_of_conclQ104TE {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ104TEConcl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.104) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  have tW := subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc
  have hup := (tW.const_mul (40 * Real.exp ((40 + 1) * 0.1))).add
    (tW.const_mul (4.09e4 * Real.exp ((40 + 1) * 0.015)))
  simp only [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun H => pMLPlanar_nonneg _ _ hq0 (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (41 * L)] with H hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 40 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 4.09e4 0.015 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have hHn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have huH : (0 : ℝ) ≤ 1 / (L : ℝ) * H := mul_nonneg hu0.le hHn
  have hx0 : (0 : ℝ) ≤ ((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) := by
    positivity
  have e1 : Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : Real.exp (-((0.015 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left e1
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 40 * Real.exp ((40 + 1) * 0.1)) hx0)
  have m2 := mul_le_mul_of_nonneg_left e2
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 4.09e4 * Real.exp ((40 + 1) * 0.015)) hx0)
  simp only [mul_one] at m1 m2
  linarith

/-- **Exponential decay for subexponentially growing widths**, given the conclusion of `theoremB_q104_TE` for block
side `L ≥ 1`: eventually `P_ML ≤ e^{-H/(200 L)}`. -/
theorem pMLPlanar_exp_decay_of_conclQ104TE {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ104TEConcl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.104) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  set K : ℝ := 40 * Real.exp ((40 + 1) * 0.1) + 4.09e4 * Real.exp ((40 + 1) * 0.015) with hK
  have hK0 : 0 ≤ K := by positivity
  have tW := (subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have tK0 := (tendsto_exp_neg_mul_nat hc).const_mul K
  rw [mul_zero] at tK0
  have tK := tK0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [tW, tK, eventually_ge_atTop (41 * L)] with H hx hk hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 40 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 4.09e4 0.015 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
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
  have m1 : 40 * Real.exp ((40 + 1) * 0.1) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      40 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 40 * Real.exp ((40 + 1) * 0.1) * 1 * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
          gcongr
      _ = _ := by ring
  have m2 : 4.09e4 * Real.exp ((40 + 1) * 0.015) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.015 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      4.09e4 * Real.exp ((40 + 1) * 0.015) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 4.09e4 * Real.exp ((40 + 1) * 0.015) * 1 * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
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
      40 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) +
        4.09e4 * Real.exp ((40 + 1) * 0.015) * Real.exp (-(2 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    rw [hK]
    ring
  linarith

/-- **The threshold at q = 0.104 for subexponentially growing widths**, from the hypotheses of
`theoremB_q104_TE`. -/
theorem pMLPlanar_tendsto_zero_subexp_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.104 3 3.29e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.104) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_of_conclQ104TE (by omega)
    (fun _q hq _W _H hW hH => theoremB_q104_TE sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq0 hq

/-- **Exponential decay at q = 0.104 for subexponentially growing widths**, from the hypotheses of
`theoremB_q104_TE`: eventually `P_ML ≤ e^{-H/(200 L)}`. -/
theorem pMLPlanar_exp_decay_subexp_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.104 3 3.29e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.104) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (sp.L : ℝ)) * (H : ℝ))) :=
  pMLPlanar_exp_decay_of_conclQ104TE (by omega)
    (fun _q hq _W _H hW hH => theoremB_q104_TE sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq

/-- **The threshold at q = 0.104 for widths bounded by a polynomial**, from the hypotheses of
`theoremB_q104_TE`. -/
theorem pMLPlanar_tendsto_zero_poly_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.104 3 3.29e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (a b k : ℕ) (hWp : ∀ H, W H ≤ a * H ^ k + b) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.104) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_subexp_q104_TE sp hV6 hD hL2 hcov hstat hW1 (subExp_of_le_poly a b k hWp) hq0 hq

/-- The threshold conclusion at q = 0.104 for block side `L`: for every `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W` and
every `q ∈ [0, 0.104]`, the ML failure probability tends to `0` and is eventually at most `e^{-H/(200 L)}`. -/
def ThresholdConclQ104TE (L : ℕ) : Prop :=
  ∀ W : ℕ → ℕ, (∀ H, 1 ≤ W H) → SubExp W → ∀ q : ℝ, 0 ≤ q → q ≤ 0.104 →
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) ∧
      ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (200 * (L : ℝ)) * (H : ℝ)))

theorem thresholdConclQ104TE_of_theoremQ104TEConcl {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ104TEConcl L) :
    ThresholdConclQ104TE L :=
  fun _W hW1 hWs _q hq0 hq =>
    ⟨pMLPlanar_tendsto_zero_of_conclQ104TE hL hB hW1 hWs hq0 hq, pMLPlanar_exp_decay_of_conclQ104TE hL hB hW1 hWs hq⟩

/-- **The threshold at q = 0.104 for all subexponential widths, certified under a sequential design**: with the
parameters of `theoremB_certified_q104_TE_seq`, either `ThresholdConclQ104TE L` holds or the design accepts with
probability at most `|J| α`. -/
theorem threshold_q104_TE_general_certified_seq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ α) :
    ThresholdConclQ104TE sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ Fintype.card J * α :=
  (theoremB_certified_q104_TE_seq sp hV6 hD hL2 hcov P hP n k hk Kc hlaw hcp).imp
    (thresholdConclQ104TE_of_theoremQ104TEConcl (by omega)) id

end QECML
