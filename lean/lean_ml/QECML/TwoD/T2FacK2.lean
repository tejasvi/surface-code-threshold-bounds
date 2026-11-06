import QECML.TwoD.T2Fac
import QECML.TwoD.T2NumK2

/-!
# T2 factors at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`, `λ = 0.032`, `κ = 1.05`, `s = 0.02`

`QECML.TwoD.T2Fac` at the parameters of the q = 0.102 certificate.

* One-move sums of the T2 move weights `t2g ε μ s` (`μ = 0.0336`) from any block: steps `≤ ε · 492.63`, links
  `≤ ε · 3975.1`, leaves `≤ ε · 320` (`t2_u0K2`, `t2_u1K2`, `t2_l0K2`).
* Route factors (`route_noB_leK2`, `route_any_leK2`): from state `A` at most `1.7289` when words may not end right
  after a link, and `3.7911` when they may end anywhere.
* Jumps (`jump_leK2`, `jump_full_leK2`): over any finite set of target blocks at block distance `≥ 12` from `c`,
  `Σ e^{-λ |e - c|_1 + s (e_y - c_y)} ≤ JbdK2`; over any finite set of targets, `≤ JFbdK2`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The tilted one-move weight is at most the rational bound of its offset. -/
theorem t2g_step_leK2 (cur b : G.Block) :
    Real.exp (0.0336 * (bdl1 cur b : ℝ) + 0.02 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤
      ((WbdK2 ((((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).1.natAbs +
        (((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).2.natAbs)
        (((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).2 : ℚ) : ℝ) := by
  have h := exp_tilt_leK2 (((b.1.val : ℤ) - cur.1.val).natAbs + ((b.2.val : ℤ) - cur.2.val).natAbs)
    ((b.2.val : ℤ) - cur.2.val)
  rw [bdl1_eq_natAbs]
  push_cast at h ⊢
  exact h

theorem t2_u0K2 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      t2g 3e-4 0.0336 0.02 cur (.step b) ≤ 3e-4 * 492.63 := by
  simp only [t2g]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hD]
  refine (Finset.sum_le_sum fun b _ => t2g_step_leK2 cur b).trans ?_
  refine (sum_offsets_le_gen 6 10 (fun v => ((WbdK2 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ))
    (fun v => Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpK2]) _) (by
      unfold Hbd; split_ifs
      · exact pow_nonneg (by norm_num [sUp]) _
      · exact pow_nonneg (by norm_num [sInv]) _))) cur).trans ?_
  have h := sum_WbdK2_6_10
  have h' : ((∑ v ∈ offBox 6 10, WbdK2 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) ≤ ((49263 / 100 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  norm_num at h' ⊢
  exact h'

theorem t2_u1K2 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
      t2g 3e-4 0.0336 0.02 cur (.link b) ≤ 3e-4 * 3975.1 := by
  simp only [t2g]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hD]
  refine (Finset.sum_le_sum fun b _ => t2g_step_leK2 cur b).trans ?_
  refine (sum_offsets_le_gen 6 21 (fun v => ((WbdK2 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ))
    (fun v => Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpK2]) _) (by
      unfold Hbd; split_ifs
      · exact pow_nonneg (by norm_num [sUp]) _
      · exact pow_nonneg (by norm_num [sInv]) _))) cur).trans ?_
  have h := sum_WbdK2_6_21
  have h' : ((∑ v ∈ offBox 6 21, WbdK2 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) ≤ ((39751 / 10 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  norm_num at h' ⊢
  exact h'

theorem t2_l0K2 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      t2g 3e-4 0.0336 0.02 cur (.leaf b) ≤ 3e-4 * 320 := by
  simp only [t2g]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
  have hcard : Tbox 6 10 0 = 320 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_10]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

/-- **Route factor, no end after a link** (bottom routes, family routes): `≤ 1.7289` from state `A`, `≤ 0.39696` from
state `B`, `≤ 1.4734` from state `C`. -/
theorem route_noB_leK2 (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g 3e-4 0.0336 0.02)
      (fun X => match X with | .A => 1 | .B => 0 | .C => 1) N X cur ≤ X.val 1.7289 0.39696 1.4734 :=
  GWsumE_le (u0 := 3e-4 * 492.63) (u1 := 3e-4 * 3975.1) (l0 := 3e-4 * 320)
    (t2g_nonneg (by norm_num) _ _) (fun cur => t2_u0K2 cur hD) (fun cur => t2_u1K2 cur hD) (fun cur => t2_l0K2 cur hD)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N X cur

/-- **Route factor, any end** (top routes): `≤ 3.7911` from state `A`. -/
theorem route_any_leK2 (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g 3e-4 0.0336 0.02) (fun _ => 1) N X cur ≤
      X.val 3.7911 1.8706 3.2308 :=
  GWsumE_le (u0 := 3e-4 * 492.63) (u1 := 3e-4 * 3975.1) (l0 := 3e-4 * 320)
    (t2g_nonneg (by norm_num) _ _) (fun cur => t2_u0K2 cur hD) (fun cur => t2_u1K2 cur hD) (fun cur => t2_l0K2 cur hD)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N X cur

/-- The jump weight from `c` to `e`: `e^{-λ |e - c|_1 + s (e_y - c_y)}`. -/
noncomputable def jwK2 (c e : G.Block) : ℝ :=
  Real.exp (-0.032 * (bdl1 c e : ℝ) + 0.02 * ((e.2.val : ℝ) - (c.2.val : ℝ)))

theorem jw_eqK2 (c e : G.Block) : jwK2 c e =
    (fun v : ℤ × ℤ => Real.exp (-0.032 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.02 * (v.2 : ℝ)))
      ((e.1.val : ℤ) - c.1.val, (e.2.val : ℤ) - c.2.val) := by
  simp only [jwK2, bdl1_eq_natAbs]
  push_cast
  ring_nf

/-- **Jumps with (R)**: over any finite set of target blocks at block distance at least `12`, the jump weights sum to
at most `JbdK2`. -/
theorem jump_leK2 (c : G.Block) (S : Finset G.Block) (hS : ∀ e ∈ S, 12 ≤ G.blockDist c e) :
    ∑ e ∈ S, jwK2 c e ≤ JbdK2 := by
  simp only [jw_eqK2]
  rw [← Finset.sum_image (f := fun v : ℤ × ℤ =>
    Real.exp (-0.032 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.02 * (v.2 : ℝ))) (offset_inj c S)]
  refine landing_leK2 _ fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  have h := hS e he
  have e1 := ndist_eq_natAbs c.1.val e.1.val
  have e2 := ndist_eq_natAbs c.2.val e.2.val
  have hd : G.blockDist c e = max (ndist c.1.val e.1.val) (ndist c.2.val e.2.val) := rfl
  simp only
  omega

/-- **Jumps without (R)**: over any finite set of target blocks, the jump weights sum to at most `JFbdK2`. -/
theorem jump_full_leK2 (c : G.Block) (S : Finset G.Block) : ∑ e ∈ S, jwK2 c e ≤ JFbdK2 := by
  simp only [jw_eqK2]
  rw [← Finset.sum_image (f := fun v : ℤ × ℤ =>
    Real.exp (-0.032 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.02 * (v.2 : ℝ))) (offset_inj c S)]
  exact landing_full_leK2 _

end S3Geom

end QECML
