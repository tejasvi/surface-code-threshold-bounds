import QECML.TwoD.HeadlineQ102
import QECML.TwoD.ThresholdWidth

/-!
# Theorem Q102 along subexponentially growing widths

`QECML.TwoD.ThresholdWidth` for the q = 0.102 certificate: seven types of width 2, constants
`(C1, s1, C2, s2, H0) = (35, 0.1, 2.5e4, 0.02, 40)`, `n_x = max(6, ⌈W/L⌉)`, `H ≥ 41 L`. `threshold_q102_main` takes
the limit along square codes; this module takes it along every width `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W` (in
particular every polynomially bounded width), with the rate `e^{-H/(100 L)}`.

* `planar_term_leN`: one term `C n_x e^{-s (n_y - H0)}` of the bound, with `n_x = max(n0, ⌈W/L⌉)`, is at most
  `C e^{(H0 + 1) s} · ((W + L + n0) e^{-c H}) · e^{-(s/L - c) H}`.
* `pMLPlanar_tendsto_zero_of_conclQ102`, `pMLPlanar_exp_decay_of_conclQ102`: given `TheoremQ102Concl L` (`L ≥ 1`),
  for `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W`, at every `q ∈ [0, 0.102]` the ML failure probability tends to `0`, and
  eventually it is at most `e^{-H/(100 L)}` (`e^{-H/28000}` for `L = 280`).
* `pMLPlanar_tendsto_zero_subexp_q102`, `pMLPlanar_exp_decay_subexp_q102`, `pMLPlanar_tendsto_zero_poly_q102`: the
  same from the hypotheses of `theoremB_q102_main`; the last one for widths bounded by a polynomial in `H`.
* `threshold_q102_general_certified`: the certified form, as `theoremB_certified_q102`: both conclusions for all such
  `W`, or the certificate accepts with probability at most `10⁻⁹`.
* `ThresholdConclQ102`, `theoremB_certified_q102_familywise`, `threshold_q102_general_familywise`: for two registered
  stage-1 programs with `D = 6`, the probability that some certificate accepts while the conclusion fails for its
  program is at most `2·10⁻⁹`.
-/

open Filter Topology Finset Classical

namespace QECML

/-- One term of a bound with `n_x = max(n0, ⌈W/L⌉)` and offset `H0`, for the planar code with `W` columns and `H`
rows and block side `L ≥ 1`. -/
theorem planar_term_leN (C s c H0 : ℝ) (hC : 0 ≤ C) (hs : 0 ≤ s) (n0 : ℕ) {L : ℕ} (hL : 1 ≤ L) (W H : ℕ) :
    C * (nxOfN n0 L W : ℝ) * Real.exp (-s * ((nyOf L H : ℝ) - H0)) ≤
      C * Real.exp ((H0 + 1) * s) * (((W : ℝ) + ((L : ℝ) + (n0 : ℝ))) * Real.exp (-(c * H))) *
        Real.exp (-((s * (1 / (L : ℝ)) - c) * H)) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hnx : (nxOfN n0 L W : ℝ) ≤ (W : ℝ) + ((L : ℝ) + (n0 : ℝ)) := by
    have h1 : (W + L - 1) / L ≤ W + L - 1 := Nat.div_le_self _ _
    have h2 : nxOfN n0 L W ≤ W + L + n0 := by
      simp only [nxOfN]
      exact max_le (by omega) (by omega)
    have h3 : ((nxOfN n0 L W : ℕ) : ℝ) ≤ ((W + L + n0 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hny : (H : ℝ) * (1 / (L : ℝ)) - 1 ≤ (nyOf L H : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := H) (b := L) (by omega)
    have h1' : (H : ℝ) < ((H / L : ℕ) : ℝ) * L + L := by exact_mod_cast h1
    simp only [nyOf]
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hLpos]
    nlinarith
  have he : Real.exp (-s * ((nyOf L H : ℝ) - H0)) ≤
      Real.exp ((H0 + 1) * s) * Real.exp (-(c * H)) * Real.exp (-((s * (1 / (L : ℝ)) - c) * H)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hny hs
    nlinarith
  have hnx0 : (0 : ℝ) ≤ nxOfN n0 L W := Nat.cast_nonneg _
  calc C * (nxOfN n0 L W : ℝ) * Real.exp (-s * ((nyOf L H : ℝ) - H0))
      ≤ C * ((W : ℝ) + ((L : ℝ) + (n0 : ℝ))) * (Real.exp ((H0 + 1) * s) * Real.exp (-(c * H)) *
          Real.exp (-((s * (1 / (L : ℝ)) - c) * H))) := by
        gcongr
    _ = _ := by ring

/-- **The threshold for subexponentially growing widths**, given the conclusion of Theorem Q102 for block side
`L ≥ 1`: for `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W`, at every `q ∈ [0, 0.102]` the ML failure probability of the
planar code with `W H` columns and `H` rows tends to `0`. -/
theorem pMLPlanar_tendsto_zero_of_conclQ102 {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ102Concl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.102) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  have tW := subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc
  have hup := (tW.const_mul (35 * Real.exp ((40 + 1) * 0.1))).add
    (tW.const_mul (2.5e4 * Real.exp ((40 + 1) * 0.02)))
  simp only [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun H => pMLPlanar_nonneg _ _ hq0 (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (41 * L)] with H hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 35 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 2.5e4 0.02 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have hHn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have huH : (0 : ℝ) ≤ 1 / (L : ℝ) * H := mul_nonneg hu0.le hHn
  have hx0 : (0 : ℝ) ≤ ((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) := by
    positivity
  have e1 : Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : Real.exp (-((0.02 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have m1 := mul_le_mul_of_nonneg_left e1
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 35 * Real.exp ((40 + 1) * 0.1)) hx0)
  have m2 := mul_le_mul_of_nonneg_left e2
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2.5e4 * Real.exp ((40 + 1) * 0.02)) hx0)
  simp only [mul_one] at m1 m2
  linarith

/-- **Exponential decay for subexponentially growing widths**, given the conclusion of Theorem Q102 for block side
`L ≥ 1`: under the hypotheses of `pMLPlanar_tendsto_zero_of_conclQ102`, eventually `P_ML ≤ e^{-H/(100 L)}`. -/
theorem pMLPlanar_exp_decay_of_conclQ102 {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ102Concl L) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.102) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hu0 : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 hL0
  have hc : (0 : ℝ) < 1 / (L : ℝ) / 200 := by positivity
  set K : ℝ := 35 * Real.exp ((40 + 1) * 0.1) + 2.5e4 * Real.exp ((40 + 1) * 0.02) with hK
  have hK0 : 0 ≤ K := by positivity
  have tW := (subExp_add hWs ((L : ℝ) + ((6 : ℕ) : ℝ)) hc).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have tK0 := (tendsto_exp_neg_mul_nat hc).const_mul K
  rw [mul_zero] at tK0
  have tK := tK0.eventually (ge_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [tW, tK, eventually_ge_atTop (41 * L)] with H hx hk hH
  have hb := hB q hq (W H) H (hW1 H) hH
  have k1 := planar_term_leN 35 0.1 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have k2 := planar_term_leN 2.5e4 0.02 (1 / (L : ℝ) / 200) 40 (by norm_num) (by norm_num) 6 hL (W H) H
  have hHn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have huH : (0 : ℝ) ≤ 1 / (L : ℝ) * H := mul_nonneg hu0.le hHn
  have hx0 : (0 : ℝ) ≤ ((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) := by
    positivity
  -- both exponential factors are at most e^{-(3/200) H / L}
  have e1 : Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-((0.02 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) :=
    Real.exp_le_exp.2 (by nlinarith)
  have c1 : (0 : ℝ) ≤ 35 * Real.exp ((40 + 1) * 0.1) := by positivity
  have c2 : (0 : ℝ) ≤ 2.5e4 * Real.exp ((40 + 1) * 0.02) := by positivity
  have m1 : 35 * Real.exp ((40 + 1) * 0.1) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.1 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      35 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 35 * Real.exp ((40 + 1) * 0.1) * 1 * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
          gcongr
      _ = _ := by ring
  have m2 : 2.5e4 * Real.exp ((40 + 1) * 0.02) *
      (((W H : ℝ) + ((L : ℝ) + ((6 : ℕ) : ℝ))) * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ)))) *
        Real.exp (-((0.02 * (1 / (L : ℝ)) - 1 / (L : ℝ) / 200) * (H : ℝ))) ≤
      2.5e4 * Real.exp ((40 + 1) * 0.02) * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    calc _ ≤ 2.5e4 * Real.exp ((40 + 1) * 0.02) * 1 * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
          gcongr
      _ = _ := by ring
  -- K e^{-(3/200) H/L} = (K e^{-(1/200) H/L}) e^{-H/(100 L)} ≤ e^{-H/(100 L)}
  have hsplit : Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) =
      Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) * Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have E1 := Real.exp_pos (-(1 / (100 * (L : ℝ)) * (H : ℝ)))
  have hfin : K * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) ≤
      Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ))) := by
    rw [hsplit, ← mul_assoc]
    calc K * Real.exp (-(1 / (L : ℝ) / 200 * (H : ℝ))) * Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ)))
        ≤ 1 * Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ))) := mul_le_mul_of_nonneg_right hk E1.le
      _ = _ := one_mul _
  have hKe : K * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) =
      35 * Real.exp ((40 + 1) * 0.1) * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) +
        2.5e4 * Real.exp ((40 + 1) * 0.02) * Real.exp (-(3 / 200 * (1 / (L : ℝ)) * (H : ℝ))) := by
    rw [hK]
    ring
  linarith

/-- **The threshold for subexponentially growing widths**, from the hypotheses of `theoremB_q102_main`. -/
theorem pMLPlanar_tendsto_zero_subexp_q102 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.102) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_of_conclQ102 (by omega)
    (fun _q hq _W _H hW hH => theoremB_q102_main sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq0 hq

/-- **Exponential decay for subexponentially growing widths**, from the hypotheses of `theoremB_q102_main`:
eventually `P_ML ≤ e^{-H/(100 L)}`. -/
theorem pMLPlanar_exp_decay_subexp_q102 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (hWs : SubExp W) {q : ℝ} (hq : q ≤ 0.102) :
    ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (100 * (sp.L : ℝ)) * (H : ℝ))) :=
  pMLPlanar_exp_decay_of_conclQ102 (by omega)
    (fun _q hq _W _H hW hH => theoremB_q102_main sp hV6 hD hL2 hcov hstat hq hW hH) hW1 hWs hq

/-- **The threshold for widths bounded by a polynomial**, from the hypotheses of `theoremB_q102_main`: if
`1 ≤ W H ≤ a H^k + b` for all `H`, the ML failure probability tends to `0` at every `q ∈ [0, 0.102]`. -/
theorem pMLPlanar_tendsto_zero_poly_q102 (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatK 2 0.102 3e-4) {W : ℕ → ℕ}
    (hW1 : ∀ H, 1 ≤ W H) (a b k : ℕ) (hWp : ∀ H, W H ≤ a * H ^ k + b) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 0.102) :
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) :=
  pMLPlanar_tendsto_zero_subexp_q102 sp hV6 hD hL2 hcov hstat hW1 (subExp_of_le_poly a b k hWp) hq0 hq

/-- **The threshold, certified, for subexponentially growing widths.** For the registered stage-1 program under V6
and `Hcov` (with `D = 6`, `L ≥ 2`), and the binomial model of the certificate's counts with the true reference rates:
either, for all `W : ℕ → ℕ` with `W ≥ 1`, `SubExp W` and every `q ∈ [0, 0.102]`, the ML failure probability tends to
`0` and is eventually at most `e^{-H/(100 L)}`, or the certificate accepts with probability at most `10⁻⁹`. -/
theorem threshold_q102_general_certified (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (K : Fin 7 → Ω → ℕ)
    (hlaw : ∀ t j, (∑ ω, if K t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp hV6 t ^ j * (1 - refRateQ102 sp hV6 t) ^ (200000 - j)) :
    (∀ W : ℕ → ℕ, (∀ H, 1 ≤ W H) → SubExp W → ∀ q : ℝ, 0 ≤ q → q ≤ 0.102 →
      Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) ∧
        ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (100 * (sp.L : ℝ)) * (H : ℝ)))) ∨
      (∑ ω, if (∀ t, K t ω ≤ 17) then P ω else 0) ≤ 1e-9 :=
  (theoremB_certified_q102 sp hV6 hD hL2 hcov P hP K hlaw).imp
    (fun hB _W hW1 hWs _q hq0 hq =>
      ⟨pMLPlanar_tendsto_zero_of_conclQ102 (by omega) hB hW1 hWs hq0 hq,
        pMLPlanar_exp_decay_of_conclQ102 (by omega) hB hW1 hWs hq⟩) id

/-- The threshold conclusion of Theorem Q102 for block side `L`: for every `W : ℕ → ℕ` with `W ≥ 1` and `SubExp W`
and every `q ∈ [0, 0.102]`, the ML failure probability tends to `0` and is eventually at most `e^{-H/(100 L)}`. -/
def ThresholdConclQ102 (L : ℕ) : Prop :=
  ∀ W : ℕ → ℕ, (∀ H, 1 ≤ W H) → SubExp W → ∀ q : ℝ, 0 ≤ q → q ≤ 0.102 →
    Tendsto (fun H : ℕ => pMLPlanar (W H - 1) (H - 1) q) atTop (𝓝 0) ∧
      ∀ᶠ H in atTop, pMLPlanar (W H - 1) (H - 1) q ≤ Real.exp (-(1 / (100 * (L : ℝ)) * (H : ℝ)))

theorem thresholdConclQ102_of_theoremQ102Concl {L : ℕ} (hL : 1 ≤ L) (hB : TheoremQ102Concl L) :
    ThresholdConclQ102 L :=
  fun _W hW1 hWs _q hq0 hq =>
    ⟨pMLPlanar_tendsto_zero_of_conclQ102 hL hB hW1 hWs hq0 hq, pMLPlanar_exp_decay_of_conclQ102 hL hB hW1 hWs hq⟩

/-- **Two certificates, family-wise, for Theorem Q102.** For two registered stage-1 programs with `D = 6` (for
instance two registered attempts) and a joint model of both certificates' counts (binomial with the true reference
rates of each program), the probability that some certificate accepts while the conclusion of Theorem Q102 fails for
its program is at most `2·10⁻⁹`. -/
theorem theoremB_certified_q102_familywise (sp1 sp2 : S3Prog) (h1V6 : sp1.V6) (h2V6 : sp2.V6)
    (h1D : 4 + 2 * sp1.R / sp1.L = 6) (h2D : 4 + 2 * sp2.R / sp2.L = 6) (h1L : 2 ≤ sp1.L) (h2L : 2 ≤ sp2.L)
    (h1cov : (sp1.toFam h1V6).Hcov) (h2cov : (sp2.toFam h2V6).Hcov)
    {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (K1 K2 : Fin 7 → Ω → ℕ)
    (h1law : ∀ t j, (∑ ω, if K1 t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp1 h1V6 t ^ j * (1 - refRateQ102 sp1 h1V6 t) ^ (200000 - j))
    (h2law : ∀ t j, (∑ ω, if K2 t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp2 h2V6 t ^ j * (1 - refRateQ102 sp2 h2V6 t) ^ (200000 - j)) :
    (∑ ω, if ((∀ t, K1 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp1.L) ∨ ((∀ t, K2 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp2.L)
      then P ω else 0) ≤ 2e-9 := by
  have hA : ∀ (sp : S3Prog) (hV6 : sp.V6), 4 + 2 * sp.R / sp.L = 6 → 2 ≤ sp.L → (sp.toFam hV6).Hcov →
      ∀ K : Fin 7 → Ω → ℕ, (∀ t j, (∑ ω, if K t ω = j then P ω else 0) =
        ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp hV6 t ^ j * (1 - refRateQ102 sp hV6 t) ^ (200000 - j)) →
      (∑ ω, if (∀ t, K t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp.L then P ω else 0) ≤ 1e-9 := by
    intro sp hV6 hD hL hcov K hlaw
    by_cases hB : TheoremQ102Concl sp.L
    · have : (∑ ω, if (∀ t, K t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp.L then P ω else 0) = 0 :=
        Finset.sum_eq_zero fun ω _ => ite_eq_right fun h => h.2 hB
      rw [this]
      norm_num
    · rcases theoremB_certified_q102 sp hV6 hD hL hcov P hP K hlaw with h | h
      · exact absurd h hB
      · refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact hP ω
        · exact le_rfl
  have e1 := hA sp1 h1V6 h1D h1L h1cov K1 h1law
  have e2 := hA sp2 h2V6 h2D h2L h2cov K2 h2law
  have hu : (∑ ω, if ((∀ t, K1 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp1.L) ∨
      ((∀ t, K2 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp2.L) then P ω else 0) ≤
      (∑ ω, if (∀ t, K1 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp1.L then P ω else 0) +
        (∑ ω, if (∀ t, K2 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp2.L then P ω else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs <;> first | linarith [hP ω] | (exfalso; tauto)
  linarith

/-- **Two certificates, family-wise, for the threshold.** For two registered stage-1 programs with `D = 6` and a joint
model of both certificates' counts, the probability that some certificate accepts while the threshold conclusion
fails for its program is at most `2·10⁻⁹`. -/
theorem threshold_q102_general_familywise (sp1 sp2 : S3Prog) (h1V6 : sp1.V6) (h2V6 : sp2.V6)
    (h1D : 4 + 2 * sp1.R / sp1.L = 6) (h2D : 4 + 2 * sp2.R / sp2.L = 6) (h1L : 2 ≤ sp1.L) (h2L : 2 ≤ sp2.L)
    (h1cov : (sp1.toFam h1V6).Hcov) (h2cov : (sp2.toFam h2V6).Hcov)
    {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (K1 K2 : Fin 7 → Ω → ℕ)
    (h1law : ∀ t j, (∑ ω, if K1 t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp1 h1V6 t ^ j * (1 - refRateQ102 sp1 h1V6 t) ^ (200000 - j))
    (h2law : ∀ t j, (∑ ω, if K2 t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * refRateQ102 sp2 h2V6 t ^ j * (1 - refRateQ102 sp2 h2V6 t) ^ (200000 - j)) :
    (∑ ω, if ((∀ t, K1 t ω ≤ 17) ∧ ¬ ThresholdConclQ102 sp1.L) ∨
      ((∀ t, K2 t ω ≤ 17) ∧ ¬ ThresholdConclQ102 sp2.L) then P ω else 0) ≤ 2e-9 := by
  have i1 : ¬ ThresholdConclQ102 sp1.L → ¬ TheoremQ102Concl sp1.L := fun h hB =>
    h (thresholdConclQ102_of_theoremQ102Concl (by omega) hB)
  have i2 : ¬ ThresholdConclQ102 sp2.L → ¬ TheoremQ102Concl sp2.L := fun h hB =>
    h (thresholdConclQ102_of_theoremQ102Concl (by omega) hB)
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_)
    (theoremB_certified_q102_familywise sp1 sp2 h1V6 h2V6 h1D h2D h1L h2L h1cov h2cov P hP K1 K2 h1law h2law)
  by_cases ha : ((∀ t, K1 t ω ≤ 17) ∧ ¬ ThresholdConclQ102 sp1.L) ∨
      ((∀ t, K2 t ω ≤ 17) ∧ ¬ ThresholdConclQ102 sp2.L)
  · have hb : ((∀ t, K1 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp1.L) ∨ ((∀ t, K2 t ω ≤ 17) ∧ ¬ TheoremQ102Concl sp2.L) :=
      ha.imp (fun h => ⟨h.1, i1 h.2⟩) (fun h => ⟨h.1, i2 h.2⟩)
    rw [ite_eq_left ha, ite_eq_left hb]
  · rw [ite_eq_right ha]
    split_ifs
    · exact hP ω
    · exact le_rfl

end QECML
