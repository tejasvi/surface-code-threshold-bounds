import QECML.TwoD.RouteCount

/-!
# The T1 count at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`, tilt `s = 0.10`

The registered geometry of the q = 0.102 certificate has `R = 1.5 L - 1`, so `D = 4 + ⌊2R/L⌋ = 6`, with `a0 = 5`,
`a1 = 16` (`h_s = 9`, `A0 = 10`, `A1 = 21`, `H0 = 2 h_s + A1 + 1 = 40`). This module is `QECML.TwoD.RouteNum` at
these parameters.

* `constsK2 = (C1, s1, C2, s2, H0, nyMin) = (35, 0.1, 2.5e4, 0.02, 40, 41)`: the bound proved at `ε = 3e-4`.
* `exp_s_boundsK2`: `1.10517 ≤ e^{0.1} ≤ 1.10518` (Taylor bound `Real.exp_bound`, five terms);
  `exp_mul_int_leK2`: `e^{0.1 k} ≤ EbdK2 k` for every integer `k`, rational.
* `sum_EbdK2_6_10`, `sum_EbdK2_6_21`: the tilted offset sums are at most `399.3` and `3513.2` (kernel);
  `card_offBox_6_10`: `|offBox 6 10| = 320`.
* `S3Fam.h2dT1count_K2`: `H2D_T1count 5 16 constsK2 3e-4` for every family with `D = 6`. With the fixed point
  `(α, β, γ) = (3.095, 1.634, 2.724)` of the transfer inequalities (`u0 = 3e-4·399.3`, `u1 = 3e-4·3513.2`,
  `l0 = 3e-4·320`), the count is at most `10 · 3.095 = 30.95 ≤ 35` times `n_x e^{-0.1 (n_y - 40)}`.
-/

open Finset

namespace QECML

/-- The constants of the bound proved at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`. -/
noncomputable def constsK2 : BoundConsts := ⟨35, 0.1, 2.5e4, 0.02, 40, 41⟩

namespace S3Geom

/-- Upper bound for `e^{0.1}`. -/
def rUpK2 : ℚ := 110518 / 100000

/-- Upper bound for `e^{-0.1}`. -/
def rInvK2 : ℚ := 90484 / 100000

/-- Rational upper bound for `e^{0.1 k}`. -/
def EbdK2 (k : ℤ) : ℚ := if 0 ≤ k then rUpK2 ^ k.toNat else rInvK2 ^ (-k).toNat

theorem exp_s_boundsK2 : (1.10517 : ℝ) ≤ Real.exp 0.1 ∧ Real.exp 0.1 ≤ 1.10518 := by
  have h := Real.exp_bound (x := 0.1) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

theorem exp_mul_int_leK2 (k : ℤ) : Real.exp (0.1 * (k : ℝ)) ≤ ((EbdK2 k : ℚ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := exp_s_boundsK2
  unfold EbdK2
  split_ifs with hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp only [Int.toNat_natCast, Rat.cast_pow, rUpK2]
    rw [show (0.1 : ℝ) * ((n : ℤ) : ℝ) = (n : ℝ) * 0.1 by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by push_cast; linarith) n
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩
    subst hn
    simp only [neg_neg, Int.toNat_natCast, Rat.cast_pow, rInvK2]
    rw [show (0.1 : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) = (n : ℝ) * (-0.1) by push_cast; ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    push_cast
    norm_num
    linarith

theorem Tbox_le_ofK2 (D A : ℕ) (t : ℚ) (h : ∑ v ∈ offBox D A, EbdK2 v.2 ≤ t) : Tbox D A 0.1 ≤ (t : ℝ) := by
  unfold Tbox
  calc ∑ v ∈ offBox D A, Real.exp (0.1 * (v.2 : ℝ)) ≤ ∑ v ∈ offBox D A, ((EbdK2 v.2 : ℚ) : ℝ) :=
        Finset.sum_le_sum fun v _ => exp_mul_int_leK2 v.2
    _ = ((∑ v ∈ offBox D A, EbdK2 v.2 : ℚ) : ℝ) := by push_cast; rfl
    _ ≤ (t : ℝ) := by exact_mod_cast h

theorem sum_EbdK2_6_10 : ∑ v ∈ offBox 6 10, EbdK2 v.2 ≤ 3993 / 10 := by decide +kernel

theorem sum_EbdK2_6_21 : ∑ v ∈ offBox 6 21, EbdK2 v.2 ≤ 35132 / 10 := by decide +kernel

theorem card_offBox_6_10 : (offBox 6 10).card = 320 := by decide +kernel

end S3Geom

namespace S3Fam

variable (fam : S3Fam)

/-- **The T1 counting bound at `(D, a0, a1) = (6, 5, 16)` is a theorem** (for `D = 6`, e.g. `R = 1.5 L - 1`): the
`ε`-weighted number of counted-block sets of valid routes is at most `35 n_x e^{-0.1 (n_y - 40)}` at `ε = 3e-4`. -/
theorem h2dT1count_K2 (hD : 4 + 2 * fam.R / fam.L = 6) : fam.H2D_T1count 5 16 constsK2 3e-4 := by
  intro nx ny hnx hny hny1
  set G := fam.geom nx ny (by omega) hny1 with hG
  have hGD : G.D = 6 := hD
  have hT0 : S3Geom.Tbox 6 10 0.1 ≤ 399.3 := by
    have := S3Geom.Tbox_le_ofK2 6 10 (3993 / 10) S3Geom.sum_EbdK2_6_10
    norm_num at this ⊢
    exact this
  have hT1 : S3Geom.Tbox 6 21 0.1 ≤ 3513.2 := by
    have := S3Geom.Tbox_le_ofK2 6 21 (35132 / 10) S3Geom.sum_EbdK2_6_21
    norm_num at this ⊢
    exact this
  have hcard : S3Geom.Tbox 6 10 0 = 320 := by
    simp only [S3Geom.Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      S3Geom.card_offBox_6_10]
    norm_num
  have hu0 : ∀ cur : G.Block, ∑ b ∈ univ.filter
      (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      (3e-4 : ℝ) * Real.exp (0.1 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤ 3e-4 * 399.3 := by
    intro cur
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.sum_offsets_le (G := G) G.D (G.D - 1 + 5) 0.1 cur
    rw [hGD] at h1 ⊢
    exact h1.trans hT0
  have hu1 : ∀ cur : G.Block, ∑ b ∈ univ.filter
      (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
      (3e-4 : ℝ) * Real.exp (0.1 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤ 3e-4 * 3513.2 := by
    intro cur
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.sum_offsets_le (G := G) G.D (G.D - 1 + 16) 0.1 cur
    rw [hGD] at h1 ⊢
    exact h1.trans hT1
  have hl0 : ∀ cur : G.Block, ∑ _b ∈ univ.filter
      (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5), (3e-4 : ℝ) ≤ 3e-4 * 320 := by
    intro cur
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
    rw [hGD] at h1 ⊢
    exact h1.trans (le_of_eq hcard)
  have h := G.routeCount_le 5 16 (ε := 3e-4) (s := 0.1) (u0 := 3e-4 * 399.3) (u1 := 3e-4 * 3513.2)
    (l0 := 3e-4 * 320) (α := 3.095) (β := 1.634) (γ := 2.724) (by norm_num) (by norm_num) hu0 hu1 hl0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have key : (G.nx : ℝ) * ((Stage1.hs 16 : ℝ) + 1) * 3.095 *
      Real.exp (-0.1 * ((G.ny : ℝ) - ((2 * Stage1.hs 16 + (G.D - 1 + 16) + 1 : ℕ) : ℝ))) ≤
      constsK2.C1 * nx * Real.exp (-constsK2.s1 * ((ny : ℝ) - constsK2.H0)) := by
    have e1 : ((2 * Stage1.hs 16 + (G.D - 1 + 16) + 1 : ℕ) : ℝ) = 40 := by
      rw [hGD]
      norm_num [Stage1.hs]
    have e2 : (Stage1.hs 16 : ℝ) = 9 := by norm_num [Stage1.hs]
    rw [e1, e2]
    simp only [constsK2]
    have hx : 0 ≤ Real.exp (-0.1 * ((ny : ℝ) - 40)) := (Real.exp_pos _).le
    have hn : (0 : ℝ) ≤ nx := Nat.cast_nonneg _
    have hnx' := mul_nonneg hn hx
    show (nx : ℝ) * (9 + 1) * 3.095 * Real.exp (-0.1 * ((ny : ℝ) - 40)) ≤
      35 * nx * Real.exp (-0.1 * ((ny : ℝ) - 40))
    have hc : (nx : ℝ) * (9 + 1) * 3.095 ≤ 35 * nx := by nlinarith
    exact mul_le_mul_of_nonneg_right hc hx
  exact h.trans key

end S3Fam

end QECML
