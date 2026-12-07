import QECML.TwoD.T2Num
import QECML.TwoD.RouteNumT354
import QECML.TwoD.T2NumK2

/-!
# T2 numerics at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`: tilts `λ = 0.028`, `κ = 1.05` (`μ = λ κ = 0.0294`), `s = 0.015`

`QECML.TwoD.T2Num` at `ε = 3.54e-4`, `s = 0.015` (the generic lemmas are those of `T2Num`).

* Exponential bounds (`Real.exp_bound`, five terms): `e^{0.0294} ≤ 1.029837`, `e^{-0.028} ≤ 0.9723884`,
  `e^{-0.013} ≤ 0.9870842`, `e^{-0.043} ≤ 0.9579114` (`e^{±0.015}` in this module).
* `exp_tilt_leT354`: `e^{μ k + s j} ≤ WbdT354 k j` (rational); `sum_WbdT354_6_10`, `sum_WbdT354_6_21`: the tilted offset sums
  `Σ_{D ≤ |v|∞ ≤ A} e^{μ |v|_1 + s v_y}` are at most `465.04` (`A = 10`) and `3525.5` (`A = 21`) (kernel).
* The landing sum: for every finite set of offsets with `|v|∞ ≥ 12 = a1 + 2 - D`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdT354`
  (`landing_leT354`), and without the restriction `≤ JFbdT354` (`landing_full_leT354`).
-/


open Finset

namespace QECML

namespace S3Geom

def sUpT354 : ℚ := 1015114 / 1000000
def sInvT354 : ℚ := 985112 / 1000000

theorem exp_s_leT354 : Real.exp 0.015 ≤ (sUpT354 : ℝ) := by
  have h := Real.exp_bound (x := 0.015) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num [sUpT354]
  linarith [h.1, h.2]

theorem exp_neg_s_leT354 : Real.exp (-0.015) ≤ (sInvT354 : ℝ) := by
  have h := Real.exp_bound (x := -0.015) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [sInvT354]
  linarith [h.1, h.2]

/-- The height factor `e^{s j}` bound at `s = 0.015`. -/
def HbdT354 (j : ℤ) : ℚ := if 0 ≤ j then sUpT354 ^ j.toNat else sInvT354 ^ (-j).toNat

theorem exp_height_leT354 (j : ℤ) : Real.exp (0.015 * (j : ℝ)) ≤ ((HbdT354 j : ℚ) : ℝ) := by
  unfold HbdT354
  split_ifs with hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simp only [Int.toNat_natCast, Rat.cast_pow]
    rw [show (0.015 : ℝ) * ((n : ℤ) : ℝ) = (n : ℝ) * 0.015 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_s_leT354 n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hn
    simp only [neg_neg, Int.toNat_natCast, Rat.cast_pow]
    rw [show (0.015 : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) = (n : ℝ) * (-0.015) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_s_leT354 n

def muUpT354 : ℚ := 1029837 / 1000000
def qUpT354 : ℚ := 9723884 / 10000000
def qpUpT354 : ℚ := 9870842 / 10000000
def qmUpT354 : ℚ := 9579114 / 10000000

theorem exp_mu_leT354 : Real.exp 0.0294 ≤ (muUpT354 : ℝ) := by
  have h := Real.exp_bound (x := 0.0294) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num [muUpT354]
  linarith [h.1, h.2]

theorem exp_neg_lam_leT354 : Real.exp (-0.028) ≤ (qUpT354 : ℝ) := by
  have h := Real.exp_bound (x := -0.028) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qUpT354]
  linarith [h.1, h.2]

theorem exp_neg_lam_sub_leT354 : Real.exp (-0.013) ≤ (qpUpT354 : ℝ) := by
  have h := Real.exp_bound (x := -0.013) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qpUpT354]
  linarith [h.1, h.2]

theorem exp_neg_lam_add_leT354 : Real.exp (-0.043) ≤ (qmUpT354 : ℝ) := by
  have h := Real.exp_bound (x := -0.043) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qmUpT354]
  linarith [h.1, h.2]

/-- Rational upper bound for `e^{μ k + s j}`. -/
def WbdT354 (k : ℕ) (j : ℤ) : ℚ := muUpT354 ^ k * HbdT354 j

theorem exp_tilt_leT354 (k : ℕ) (j : ℤ) :
    Real.exp (0.0294 * (k : ℝ) + 0.015 * (j : ℝ)) ≤ ((WbdT354 k j : ℚ) : ℝ) := by
  rw [Real.exp_add, WbdT354, Rat.cast_mul]
  refine mul_le_mul ?_ (exp_height_leT354 j) (Real.exp_pos _).le
    (Rat.cast_nonneg.2 (pow_nonneg (by norm_num [muUpT354]) _))
  rw [show (0.0294 : ℝ) * (k : ℝ) = (k : ℝ) * 0.0294 by ring, Real.exp_nat_mul, Rat.cast_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_mu_leT354 k

theorem sum_WbdT354_6_10 : ∑ v ∈ offBox 6 10, WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤ 46504 / 100 := by decide +kernel

theorem sum_WbdT354_6_21 : ∑ v ∈ offBox 6 21, WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤ 35255 / 10 := by decide +kernel

theorem rq_boundsT354 : (0 : ℝ) ≤ (qUpT354 : ℝ) ∧ (qUpT354 : ℝ) < 1 ∧ (0 : ℝ) ≤ (qpUpT354 : ℝ) ∧ (qpUpT354 : ℝ) < 1 ∧
    (0 : ℝ) ≤ (qmUpT354 : ℝ) ∧ (qmUpT354 : ℝ) < 1 := by
  norm_num [qUpT354, qpUpT354, qmUpT354]

/-- The landing weight factorizes: `e^{-λ (|x| + |y|) + s y} ≤ qUpT354^{|x|} · gy(y)`. -/
theorem landing_weight_leT354 (x y : ℤ) :
    Real.exp (-0.028 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.015 * (y : ℝ)) ≤
      (qUpT354 : ℝ) ^ x.natAbs * gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) y := by
  have e1 : -0.028 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.015 * (y : ℝ) =
      (x.natAbs : ℝ) * (-0.028) + (-0.028 * (y.natAbs : ℝ) + 0.015 * (y : ℝ)) := by
    push_cast
    ring
  rw [e1, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_leT354 _) ?_ (Real.exp_pos _).le
    (pow_nonneg rq_boundsT354.1 _)
  unfold gy
  split_ifs with hy
  · have e2 : -0.028 * (y.natAbs : ℝ) + 0.015 * (y : ℝ) = (y.natAbs : ℝ) * (-0.013) := by
      have : (y.natAbs : ℝ) = (y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hy)]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_sub_leT354 _
  · have e2 : -0.028 * (y.natAbs : ℝ) + 0.015 * (y : ℝ) = (y.natAbs : ℝ) * (-0.043) := by
      have : (y.natAbs : ℝ) = -(y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast (not_le.1 hy))]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_add_leT354 _

/-- The landing bound `J` (offsets with `|v|∞ ≥ 12`). -/
noncomputable def JbdT354 : ℝ :=
  2 * ((qUpT354 : ℝ) ^ 12 / (1 - qUpT354)) * (1 / (1 - (qpUpT354 : ℝ)) + qmUpT354 / (1 - qmUpT354)) +
    (∑ k ∈ Finset.range 12, (qUpT354 : ℝ) ^ k + ∑ k ∈ Finset.Icc 1 11, (qUpT354 : ℝ) ^ k) *
      ((qpUpT354 : ℝ) ^ 12 / (1 - qpUpT354) + (qmUpT354 : ℝ) ^ 12 / (1 - qmUpT354))

/-- The full landing bound (all offsets). -/
noncomputable def JFbdT354 : ℝ := (1 + (qUpT354 : ℝ)) / (1 - qUpT354) * (1 / (1 - (qpUpT354 : ℝ)) + qmUpT354 / (1 - qmUpT354))

/-- **The landing sum**: over any finite set of offsets with `|v|∞ ≥ 12`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdT354`. -/
theorem landing_leT354 (V : Finset (ℤ × ℤ)) (hV : ∀ v ∈ V, 12 ≤ max v.1.natAbs v.2.natAbs) :
    ∑ v ∈ V, Real.exp (-0.028 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ)) ≤ JbdT354 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  have hf : ∀ x : ℤ, 0 ≤ (qUpT354 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leT354 v.1 v.2).trans ?_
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

/-- **The full landing sum** (no restriction on the offsets): `Σ e^{-λ |v|_1 + s v_y} ≤ JFbdT354`. -/
theorem landing_full_leT354 (V : Finset (ℤ × ℤ)) :
    ∑ v ∈ V, Real.exp (-0.028 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ)) ≤ JFbdT354 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  have hf : ∀ x : ℤ, 0 ≤ (qUpT354 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leT354 v.1 v.2).trans ((sum_prod_le_proj hf hg _).trans ?_)
  exact mul_le_mul (sum_abs_pow_le hq0 hq1 _) (sum_gy_le hp0 hp1 hm0 hm1 _) (Finset.sum_nonneg fun y _ => hg y)
    (by positivity)

end S3Geom

end QECML
