import QECML.TwoD.T2Num
import QECML.TwoD.RouteNumE329
import QECML.TwoD.T2NumK2

/-!
# T2 numerics at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`: tilts `λ = 0.03`, `κ = 1.05` (`μ = λ κ = 0.0315`), `s = 0.015`

`QECML.TwoD.T2Num` at `ε = 3.29e-4`, `s = 0.015` (the generic lemmas are those of `T2Num`).

* Exponential bounds (`Real.exp_bound`, five terms): `e^{0.0315} ≤ 1.032002`, `e^{-0.03} ≤ 0.9704456`,
  `e^{-0.015} ≤ 0.985112`, `e^{-0.045} ≤ 0.9559975` (`e^{±0.015}` in this module).
* `exp_tilt_leE329`: `e^{μ k + s j} ≤ WbdE329 k j` (rational); `sum_WbdE329_6_10`, `sum_WbdE329_6_21`: the tilted offset sums
  `Σ_{D ≤ |v|∞ ≤ A} e^{μ |v|_1 + s v_y}` are at most `477.61` (`A = 10`) and `3712.7` (`A = 21`) (kernel).
* The landing sum: for every finite set of offsets with `|v|∞ ≥ 12 = a1 + 2 - D`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdE329`
  (`landing_leE329`), and without the restriction `≤ JFbdE329` (`landing_full_leE329`).
-/


open Finset

namespace QECML

namespace S3Geom

def sUpE329 : ℚ := 1015114 / 1000000
def sInvE329 : ℚ := 985112 / 1000000

theorem exp_s_leE329 : Real.exp 0.015 ≤ (sUpE329 : ℝ) := by
  have h := Real.exp_bound (x := 0.015) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num [sUpE329]
  linarith [h.1, h.2]

theorem exp_neg_s_leE329 : Real.exp (-0.015) ≤ (sInvE329 : ℝ) := by
  have h := Real.exp_bound (x := -0.015) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [sInvE329]
  linarith [h.1, h.2]

/-- The height factor `e^{s j}` bound at `s = 0.015`. -/
def HbdE329 (j : ℤ) : ℚ := if 0 ≤ j then sUpE329 ^ j.toNat else sInvE329 ^ (-j).toNat

theorem exp_height_leE329 (j : ℤ) : Real.exp (0.015 * (j : ℝ)) ≤ ((HbdE329 j : ℚ) : ℝ) := by
  unfold HbdE329
  split_ifs with hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    simp only [Int.toNat_natCast, Rat.cast_pow]
    rw [show (0.015 : ℝ) * ((n : ℤ) : ℝ) = (n : ℝ) * 0.015 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_s_leE329 n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, j = -(n : ℤ) := ⟨(-j).toNat, by omega⟩
    subst hn
    simp only [neg_neg, Int.toNat_natCast, Rat.cast_pow]
    rw [show (0.015 : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) = (n : ℝ) * (-0.015) by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_s_leE329 n

def muUpE329 : ℚ := 1032002 / 1000000
def qUpE329 : ℚ := 9704456 / 10000000
def qpUpE329 : ℚ := 985112 / 1000000
def qmUpE329 : ℚ := 9559975 / 10000000

theorem exp_mu_leE329 : Real.exp 0.0315 ≤ (muUpE329 : ℝ) := by
  have h := Real.exp_bound (x := 0.0315) (by norm_num [abs_of_pos]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num [muUpE329]
  linarith [h.1, h.2]

theorem exp_neg_lam_leE329 : Real.exp (-0.03) ≤ (qUpE329 : ℝ) := by
  have h := Real.exp_bound (x := -0.03) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qUpE329]
  linarith [h.1, h.2]

theorem exp_neg_lam_sub_leE329 : Real.exp (-0.015) ≤ (qpUpE329 : ℝ) := by
  have h := Real.exp_bound (x := -0.015) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qpUpE329]
  linarith [h.1, h.2]

theorem exp_neg_lam_add_leE329 : Real.exp (-0.045) ≤ (qmUpE329 : ℝ) := by
  have h := Real.exp_bound (x := -0.045) (by norm_num [abs_of_neg]) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_neg] at h
  rw [abs_le] at h
  norm_num [qmUpE329]
  linarith [h.1, h.2]

/-- Rational upper bound for `e^{μ k + s j}`. -/
def WbdE329 (k : ℕ) (j : ℤ) : ℚ := muUpE329 ^ k * HbdE329 j

theorem exp_tilt_leE329 (k : ℕ) (j : ℤ) :
    Real.exp (0.0315 * (k : ℝ) + 0.015 * (j : ℝ)) ≤ ((WbdE329 k j : ℚ) : ℝ) := by
  rw [Real.exp_add, WbdE329, Rat.cast_mul]
  refine mul_le_mul ?_ (exp_height_leE329 j) (Real.exp_pos _).le
    (Rat.cast_nonneg.2 (pow_nonneg (by norm_num [muUpE329]) _))
  rw [show (0.0315 : ℝ) * (k : ℝ) = (k : ℝ) * 0.0315 by ring, Real.exp_nat_mul, Rat.cast_pow]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_mu_leE329 k

theorem sum_WbdE329_6_10 : ∑ v ∈ offBox 6 10, WbdE329 (v.1.natAbs + v.2.natAbs) v.2 ≤ 47761 / 100 := by decide +kernel

theorem sum_WbdE329_6_21 : ∑ v ∈ offBox 6 21, WbdE329 (v.1.natAbs + v.2.natAbs) v.2 ≤ 37127 / 10 := by decide +kernel

theorem rq_boundsE329 : (0 : ℝ) ≤ (qUpE329 : ℝ) ∧ (qUpE329 : ℝ) < 1 ∧ (0 : ℝ) ≤ (qpUpE329 : ℝ) ∧ (qpUpE329 : ℝ) < 1 ∧
    (0 : ℝ) ≤ (qmUpE329 : ℝ) ∧ (qmUpE329 : ℝ) < 1 := by
  norm_num [qUpE329, qpUpE329, qmUpE329]

/-- The landing weight factorizes: `e^{-λ (|x| + |y|) + s y} ≤ qUpE329^{|x|} · gy(y)`. -/
theorem landing_weight_leE329 (x y : ℤ) :
    Real.exp (-0.03 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.015 * (y : ℝ)) ≤
      (qUpE329 : ℝ) ^ x.natAbs * gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) y := by
  have e1 : -0.03 * ((x.natAbs + y.natAbs : ℕ) : ℝ) + 0.015 * (y : ℝ) =
      (x.natAbs : ℝ) * (-0.03) + (-0.03 * (y.natAbs : ℝ) + 0.015 * (y : ℝ)) := by
    push_cast
    ring
  rw [e1, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_leE329 _) ?_ (Real.exp_pos _).le
    (pow_nonneg rq_boundsE329.1 _)
  unfold gy
  split_ifs with hy
  · have e2 : -0.03 * (y.natAbs : ℝ) + 0.015 * (y : ℝ) = (y.natAbs : ℝ) * (-0.015) := by
      have : (y.natAbs : ℝ) = (y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hy)]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_sub_leE329 _
  · have e2 : -0.03 * (y.natAbs : ℝ) + 0.015 * (y : ℝ) = (y.natAbs : ℝ) * (-0.045) := by
      have : (y.natAbs : ℝ) = -(y : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast (not_le.1 hy))]
      rw [this]
      ring
    rw [e2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_add_leE329 _

/-- The landing bound `J` (offsets with `|v|∞ ≥ 12`). -/
noncomputable def JbdE329 : ℝ :=
  2 * ((qUpE329 : ℝ) ^ 12 / (1 - qUpE329)) * (1 / (1 - (qpUpE329 : ℝ)) + qmUpE329 / (1 - qmUpE329)) +
    (∑ k ∈ Finset.range 12, (qUpE329 : ℝ) ^ k + ∑ k ∈ Finset.Icc 1 11, (qUpE329 : ℝ) ^ k) *
      ((qpUpE329 : ℝ) ^ 12 / (1 - qpUpE329) + (qmUpE329 : ℝ) ^ 12 / (1 - qmUpE329))

/-- The full landing bound (all offsets). -/
noncomputable def JFbdE329 : ℝ := (1 + (qUpE329 : ℝ)) / (1 - qUpE329) * (1 / (1 - (qpUpE329 : ℝ)) + qmUpE329 / (1 - qmUpE329))

/-- **The landing sum**: over any finite set of offsets with `|v|∞ ≥ 12`, `Σ e^{-λ |v|_1 + s v_y} ≤ JbdE329`. -/
theorem landing_leE329 (V : Finset (ℤ × ℤ)) (hV : ∀ v ∈ V, 12 ≤ max v.1.natAbs v.2.natAbs) :
    ∑ v ∈ V, Real.exp (-0.03 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ)) ≤ JbdE329 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsE329
  have hf : ∀ x : ℤ, 0 ≤ (qUpE329 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leE329 v.1 v.2).trans ?_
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

/-- **The full landing sum** (no restriction on the offsets): `Σ e^{-λ |v|_1 + s v_y} ≤ JFbdE329`. -/
theorem landing_full_leE329 (V : Finset (ℤ × ℤ)) :
    ∑ v ∈ V, Real.exp (-0.03 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ)) ≤ JFbdE329 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsE329
  have hf : ∀ x : ℤ, 0 ≤ (qUpE329 : ℝ) ^ x.natAbs := fun x => pow_nonneg hq0 _
  have hg : ∀ y : ℤ, 0 ≤ gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) y := gy_nonneg hp0 hm0
  refine (Finset.sum_le_sum fun v _ => landing_weight_leE329 v.1 v.2).trans ((sum_prod_le_proj hf hg _).trans ?_)
  exact mul_le_mul (sum_abs_pow_le hq0 hq1 _) (sum_gy_le hp0 hp1 hm0 hm1 _) (Finset.sum_nonneg fun y _ => hg y)
    (by positivity)

end S3Geom

end QECML
