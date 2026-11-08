import QECML.TwoD.RouteNumK2

/-!
# The T1 count at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`, tilt `s = 0.10`

`QECML.TwoD.RouteNumK2` at `ε = 3.29e-4`. The tilted offset sums at tilt `0.1` do not depend on `ε` and are those of
`RouteNumK2` (`399.3` and `3513.2`, and `|S0| = 320`); the fixed point of the route grammar is
`(α, β, γ) = (3.532, 1.788, 3.068)`, so `C1 = (h_s + 1) α = 35.32 ≤ 36`.

* `constsE329`: the constants `(C1, s1, C2, s2, H0, nyMin) = (36, 0.1, 3.8e4, 0.015, 40, 41)`.
* `S3Fam.h2dT1count_E329`: `H2D_T1count 5 16 constsE329 3.29e-4` for every family with `D = 6`.
-/

open Finset

namespace QECML

/-- The constants of the bound proved at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`. -/
noncomputable def constsE329 : BoundConsts := ⟨36, 0.1, 3.8e4, 0.015, 40, 41⟩

namespace S3Fam

variable (fam : S3Fam)

/-- **The T1 counting bound at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`** (for `D = 6`): the `ε`-weighted number of
counted-block sets of valid routes is at most `36 n_x e^{-0.1 (n_y - 40)}`. -/
theorem h2dT1count_E329 (hD : 4 + 2 * fam.R / fam.L = 6) : fam.H2D_T1count 5 16 constsE329 3.29e-4 := by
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
      (3.29e-4 : ℝ) * Real.exp (0.1 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤ 3.29e-4 * 399.3 := by
    intro cur
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.sum_offsets_le (G := G) G.D (G.D - 1 + 5) 0.1 cur
    rw [hGD] at h1 ⊢
    exact h1.trans hT0
  have hu1 : ∀ cur : G.Block, ∑ b ∈ univ.filter
      (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
      (3.29e-4 : ℝ) * Real.exp (0.1 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤ 3.29e-4 * 3513.2 := by
    intro cur
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.sum_offsets_le (G := G) G.D (G.D - 1 + 16) 0.1 cur
    rw [hGD] at h1 ⊢
    exact h1.trans hT1
  have hl0 : ∀ cur : G.Block, ∑ _b ∈ univ.filter
      (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5), (3.29e-4 : ℝ) ≤ 3.29e-4 * 320 := by
    intro cur
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 := S3Geom.card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
    rw [hGD] at h1 ⊢
    exact h1.trans (le_of_eq hcard)
  have h := G.routeCount_le 5 16 (ε := 3.29e-4) (s := 0.1) (u0 := 3.29e-4 * 399.3) (u1 := 3.29e-4 * 3513.2)
    (l0 := 3.29e-4 * 320) (α := 3.532) (β := 1.788) (γ := 3.068) (by norm_num) (by norm_num) hu0 hu1 hl0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have key : (G.nx : ℝ) * ((Stage1.hs 16 : ℝ) + 1) * 3.532 *
      Real.exp (-0.1 * ((G.ny : ℝ) - ((2 * Stage1.hs 16 + (G.D - 1 + 16) + 1 : ℕ) : ℝ))) ≤
      constsE329.C1 * nx * Real.exp (-constsE329.s1 * ((ny : ℝ) - constsE329.H0)) := by
    have e1 : ((2 * Stage1.hs 16 + (G.D - 1 + 16) + 1 : ℕ) : ℝ) = 40 := by
      rw [hGD]
      norm_num [Stage1.hs]
    have e2 : (Stage1.hs 16 : ℝ) = 9 := by norm_num [Stage1.hs]
    rw [e1, e2]
    simp only [constsE329]
    have hx : 0 ≤ Real.exp (-0.1 * ((ny : ℝ) - 40)) := (Real.exp_pos _).le
    have hn : (0 : ℝ) ≤ nx := Nat.cast_nonneg _
    have hnx' := mul_nonneg hn hx
    show (nx : ℝ) * (9 + 1) * 3.532 * Real.exp (-0.1 * ((ny : ℝ) - 40)) ≤
      36 * nx * Real.exp (-0.1 * ((ny : ℝ) - 40))
    have hc : (nx : ℝ) * (9 + 1) * 3.532 ≤ 36 * nx := by nlinarith
    exact mul_le_mul_of_nonneg_right hc hx
  exact h.trans key

end S3Fam

end QECML
