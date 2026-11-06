import QECML.TwoD.T2Num
import QECML.TwoD.RouteNumK2

/-!
# T2 numerics at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`: tilts `λ = 0.032`, `κ = 1.05` (`μ = λ κ = 0.0336`), `s = 0.02`

`QECML.TwoD.T2Num` at the parameters of the q = 0.102 certificate (the generic lemmas are those of `T2Num`).

* Exponential bounds (`Real.exp_bound`, five terms): `e^{0.0336} ≤ 1.034171`, `e^{-0.032} ≤ 0.9685066`,
  `e^{-0.012} ≤ 0.9880718`, `e^{-0.052} ≤ 0.9493289` (`e^{±0.02}` as in `T2Num`).
* `exp_tilt_leK2`: `e^{μ k + s j} ≤ WbdK2 k j` (rational); `sum_WbdK2_6_10`, `sum_WbdK2_6_21`: the tilted offset sums
  `Σ_{D ≤ |v|∞ ≤ A} e^{μ |v|_1 + s v_y}` are at most `492.63` (`A = 10`) and `3975.1` (`A = 21`) (kernel).
* The landing sum: for every finite set of offsets with `|v|∞ ≥ 12 = a1 + 2 - D`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdK2`
  (`landing_leK2`), and without the restriction `≤ JFbdK2` (`landing_full_leK2`).
-/

open Finset

namespace QECML

namespace S3Geom

def muUpK2 : ℚ := 1034171 / 1000000
def qUpK2 : ℚ := 4842533 / 5000000
def qpUpK2 : ℚ := 4940359 / 5000000
def qmUpK2 : ℚ := 9493289 / 10000000

theorem exp_mu_leK2 : Real.exp 0.0336 ≤ (muUpK2 : ℝ) := by
  have h := Real.exp_bound (x := 0.0336) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num [muUpK2]
  linarith [h.1, h.2]

theorem exp_neg_lam_leK2 : Real.exp (-0.032) ≤ (qUpK2 : ℝ) := by
  have h := Real.exp_bound (x := -0.032) (by norm_num [abs_of_neg]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qUpK2]
  linarith [h.1, h.2]

theorem exp_neg_lam_sub_leK2 : Real.exp (-0.012) ≤ (qpUpK2 : ℝ) := by
  have h := Real.exp_bound (x := -0.012) (by norm_num [abs_of_neg]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qpUpK2]
  linarith [h.1, h.2]

theorem exp_neg_lam_add_leK2 : Real.exp (-0.052) ≤ (qmUpK2 : ℝ) := by
  have h := Real.exp_bound (x := -0.052) (by norm_num [abs_of_neg]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qmUpK2]
  linarith [h.1, h.2]

/-- Rational upper bound for `e^{μ k + s j}`. -/
def WbdK2 (k : ℕ) (j : ℤ) : ℚ := muUpK2 ^ k * Hbd j

theorem exp_tilt_leK2 (k : ℕ) (j : ℤ) :
    Real.exp (0.0336 * (k : ℝ) + 0.02 * (j : ℝ)) ≤ ((WbdK2 k j : ℚ) : ℝ) := by
  rw [Real.exp_add, WbdK2, Rat.cast_mul]
  refine mul_le_mul ?_ (exp_height_le j) (Real.exp_pos _).le
    (Rat.cast_nonneg.2 (pow_nonneg (by norm_num [muUpK2]) _))
  rw [show (0.0336 : ℝ) * (k : ℝ) = (k : ℝ) * 0.0336 by ring, Real.exp_nat_mul, Rat.cast_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_mu_leK2 k

theorem sum_WbdK2_6_10 : ∑ v ∈ offBox 6 10, WbdK2 (v.1.natAbs + v.2.natAbs) v.2 ≤ 49263 / 100 := by decide +kernel

theorem sum_WbdK2_6_21 : ∑ v ∈ offBox 6 21, WbdK2 (v.1.natAbs + v.2.natAbs) v.2 ≤ 39751 / 10 := by decide +kernel

theorem card_offBox_6_21 : (offBox 6 21).card = 1728 := by decide +kernel

/-- `Σ_{x ∈ X} q^{|x|} ≤ Σ_{k ≤ 11} q^k + Σ_{1 ≤ k ≤ 11} q^k` when every `|x| ≤ 11`. -/
theorem sum_abs_pow_le_box11 {q : ℝ} (hq0 : 0 ≤ q) (X : Finset ℤ) (hX : ∀ x ∈ X, x.natAbs ≤ 11) :
    ∑ x ∈ X, q ^ x.natAbs ≤ ∑ k ∈ Finset.range 12, q ^ k + ∑ k ∈ Finset.Icc 1 11, q ^ k := by
  rw [← Finset.sum_filter_add_sum_filter_not X (fun x => 0 ≤ x)]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_image (f := fun k : ℕ => q ^ k) (natAbs_inj_nonneg X)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => pow_nonneg hq0 k
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    have := hX x (Finset.mem_filter.1 hx).1
    exact Finset.mem_range.2 (by omega)
  · rw [← Finset.sum_image (f := fun k : ℕ => q ^ k) (natAbs_inj_neg X)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => pow_nonneg hq0 k
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    have h1 := hX x (Finset.mem_filter.1 hx).1
    have h2 := (Finset.mem_filter.1 hx).2
    exact Finset.mem_Icc.2 ⟨by omega, h1⟩

theorem rq_boundsK2 : (0 : ℝ) ≤ (qUpK2 : ℝ) ∧ (qUpK2 : ℝ) < 1 ∧ (0 : ℝ) ≤ (qpUpK2 : ℝ) ∧ (qpUpK2 : ℝ) < 1 ∧
    (0 : ℝ) ≤ (qmUpK2 : ℝ) ∧ (qmUpK2 : ℝ) < 1 := by
  norm_num [qUpK2, qpUpK2, qmUpK2]

/-- The landing weight factorizes: `e^{-λ (|x| + |y|) + s y} ≤ qUpK2^{|x|} · gy(y)`. -/
theorem landing_weight_leK2 (x y : ℤ) :
    Real.exp (-0.032 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.02 * (y : ℝ)) ≤
      (qUpK2 : ℝ) ^ x.natAbs * gy (qpUpK2 : ℝ) (qmUpK2 : ℝ) y := by
  have e1 : -0.032 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.02 * (y : ℝ) =
      (x.natAbs : ℝ) * (-0.032) + (-0.032 * (y.natAbs : ℝ) + 0.02 * (y : ℝ)) := by
    push_cast
    ring
  rw [e1, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_leK2 _) ?_ (Real.exp_pos _).le
    (pow_nonneg rq_boundsK2.1 _)
  unfold gy
  split_ifs with hy
  · have e2 : -0.032 * (y.natAbs : ℝ) + 0.02 * (y : ℝ) = (y.natAbs : ℝ) * (-0.012) := by
      have : (y.natAbs : ℝ) = (y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hy)]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_sub_leK2 _
  · have e2 : -0.032 * (y.natAbs : ℝ) + 0.02 * (y : ℝ) = (y.natAbs : ℝ) * (-0.052) := by
      have : (y.natAbs : ℝ) = -(y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast (not_le.1 hy))]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_add_leK2 _

/-- The landing bound `J` (offsets with `|v|∞ ≥ 12`). -/
noncomputable def JbdK2 : ℝ :=
  2 * ((qUpK2 : ℝ) ^ 12 / (1 - qUpK2)) * (1 / (1 - (qpUpK2 : ℝ)) + qmUpK2 / (1 - qmUpK2)) +
    (∑ k ∈ Finset.range 12, (qUpK2 : ℝ) ^ k + ∑ k ∈ Finset.Icc 1 11, (qUpK2 : ℝ) ^ k) *
      ((qpUpK2 : ℝ) ^ 12 / (1 - qpUpK2) + (qmUpK2 : ℝ) ^ 12 / (1 - qmUpK2))

/-- The full landing bound (all offsets). -/
noncomputable def JFbdK2 : ℝ := (1 + (qUpK2 : ℝ)) / (1 - qUpK2) * (1 / (1 - (qpUpK2 : ℝ)) + qmUpK2 / (1 - qmUpK2))

/-- **The landing sum**: over any finite set of offsets with `|v|∞ ≥ 12`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdK2`. -/
theorem landing_leK2 (V : Finset (ℤ × ℤ)) (hV : ∀ v ∈ V, 12 ≤ max v.1.natAbs v.2.natAbs) :
    ∑ v ∈ V, Real.exp (-0.032 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.02 * (v.2 : ℝ)) ≤ JbdK2 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsK2
  have hf : ∀ x : ℤ, 0 ≤ (qUpK2 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpK2 : ℝ) (qmUpK2 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leK2 v.1 v.2).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not V (fun v => 12 ≤ v.1.natAbs)]
  refine add_le_add ((sum_prod_le_proj hf hg _).trans ?_) ((sum_prod_le_proj hf hg _).trans ?_)
  · refine mul_le_mul (sum_abs_pow_le_tail hq0 hq1 _ fun x hx => ?_) (sum_gy_le hp0 hp1 hm0 hm1 _)
      (Finset.sum_nonneg fun y _ => hg y) (by positivity)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 hv).2
  · refine mul_le_mul (sum_abs_pow_le_box11 hq0 _ fun x hx => ?_) (sum_gy_le_tail hp0 hp1 hm0 hm1 _ fun y hy => ?_)
      (Finset.sum_nonneg fun y _ => hg y) (by positivity)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      have := (Finset.mem_filter.1 hv).2
      omega
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      have h1 := (Finset.mem_filter.1 hv).2
      have h2 := hV v (Finset.mem_filter.1 hv).1
      omega

/-- **The full landing sum** (no restriction on the offsets): `Σ e^{-λ |v|_1 + s v_y} ≤ JFbdK2`. -/
theorem landing_full_leK2 (V : Finset (ℤ × ℤ)) :
    ∑ v ∈ V, Real.exp (-0.032 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.02 * (v.2 : ℝ)) ≤ JFbdK2 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsK2
  have hf : ∀ x : ℤ, 0 ≤ (qUpK2 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpK2 : ℝ) (qmUpK2 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leK2 v.1 v.2).trans ((sum_prod_le_proj hf hg _).trans ?_)
  exact mul_le_mul (sum_abs_pow_le hq0 hq1 _) (sum_gy_le hp0 hp1 hm0 hm1 _) (Finset.sum_nonneg fun y _ => hg y)
    (by positivity)

end S3Geom

end QECML
