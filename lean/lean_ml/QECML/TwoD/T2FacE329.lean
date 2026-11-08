import QECML.TwoD.T2Fac
import QECML.TwoD.T2NumE329
import QECML.TwoD.T2FacK2

/-!
# T2 factors at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`, `λ = 0.03`, `κ = 1.05`, `s = 0.015`

`QECML.TwoD.T2Fac` at `ε = 3.29e-4`, `s = 0.015`.

* One-move sums of the T2 move weights `t2g ε μ s` (`μ = 0.0315`) from any block: steps `≤ ε · 477.61`, links
  `≤ ε · 3712.7`, leaves `≤ ε · 320` (`t2_u0E329`, `t2_u1E329`, `t2_l0E329`).
* Route factors (`route_noB_leE329`, `route_any_leE329`): from state `A` at most `1.8433` when words may not end right
  after a link, and `4.0947` when they may end anywhere.
* Jumps (`jump_leE329`, `jump_full_leE329`): over any finite set of target blocks at block distance `≥ 12` from `c`,
  `Σ e^{-λ |e - c|_1 + s (e_y - c_y)} ≤ JbdE329`; over any finite set of targets, `≤ JFbdE329`.
-/


open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The tilted one-move weight is at most the rational bound of its offset. -/
theorem t2g_step_leE329 (cur b : G.Block) :
    Real.exp (0.0315 * (bdl1 cur b : ℝ) + 0.015 * ((b.2.val : ℝ) - (cur.2.val : ℝ))) ≤
      ((WbdE329 ((((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).1.natAbs +
        (((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).2.natAbs)
        (((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) : ℤ × ℤ).2 : ℚ) : ℝ) := by
  have h := exp_tilt_leE329 (((b.1.val : ℤ) - cur.1.val).natAbs + ((b.2.val : ℤ) - cur.2.val).natAbs)
    ((b.2.val : ℤ) - cur.2.val)
  rw [bdl1_eq_natAbs]
  push_cast at h ⊢
  exact h

theorem t2_u0E329 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      t2g 3.29e-4 0.0315 0.015 cur (.step b) ≤ 3.29e-4 * 477.61 := by
  simp only [t2g]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hD]
  refine (Finset.sum_le_sum fun b _ => t2g_step_leE329 cur b).trans ?_
  refine (sum_offsets_le_gen 6 10 (fun v => ((WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ))
    (fun v => Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpE329]) _) (by
      unfold HbdE329; split_ifs
      · exact pow_nonneg (by norm_num [sUpE329]) _
      · exact pow_nonneg (by norm_num [sInvE329]) _))) cur).trans ?_
  have h := sum_WbdE329_6_10
  have h' : ((∑ v ∈ offBox 6 10, WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) ≤ ((47761 / 100 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  norm_num at h' ⊢
  exact h'

theorem t2_u1E329 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
      t2g 3.29e-4 0.0315 0.015 cur (.link b) ≤ 3.29e-4 * 3712.7 := by
  simp only [t2g]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hD]
  refine (Finset.sum_le_sum fun b _ => t2g_step_leE329 cur b).trans ?_
  refine (sum_offsets_le_gen 6 21 (fun v => ((WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ))
    (fun v => Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpE329]) _) (by
      unfold HbdE329; split_ifs
      · exact pow_nonneg (by norm_num [sUpE329]) _
      · exact pow_nonneg (by norm_num [sInvE329]) _))) cur).trans ?_
  have h := sum_WbdE329_6_21
  have h' : ((∑ v ∈ offBox 6 21, WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) ≤ ((37127 / 10 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  norm_num at h' ⊢
  exact h'

theorem t2_l0E329 (cur : G.Block) (hD : G.D = 6) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      t2g 3.29e-4 0.0315 0.015 cur (.leaf b) ≤ 3.29e-4 * 320 := by
  simp only [t2g]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
  have hcard : Tbox 6 10 0 = 320 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_10]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

/-- **Route factor, no end after a link** (bottom routes, family routes): `≤ 1.8433` from state `A`, `≤ 0.45321` from
state `B`, `≤ 1.5536` from state `C`. -/
theorem route_noB_leE329 (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g 3.29e-4 0.0315 0.015)
      (fun X => match X with | .A => 1 | .B => 0 | .C => 1) N X cur ≤ X.val 1.8433 0.45321 1.5536 :=
  GWsumE_le (u0 := 3.29e-4 * 477.61) (u1 := 3.29e-4 * 3712.7) (l0 := 3.29e-4 * 320)
    (t2g_nonneg (by norm_num) _ _) (fun cur => t2_u0E329 cur hD) (fun cur => t2_u1E329 cur hD) (fun cur => t2_l0E329 cur hD)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N X cur

/-- **Route factor, any end** (top routes): `≤ 4.0947` from state `A`. -/
theorem route_any_leE329 (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g 3.29e-4 0.0315 0.015) (fun _ => 1) N X cur ≤
      X.val 4.0947 2.0068 3.4513 :=
  GWsumE_le (u0 := 3.29e-4 * 477.61) (u1 := 3.29e-4 * 3712.7) (l0 := 3.29e-4 * 320)
    (t2g_nonneg (by norm_num) _ _) (fun cur => t2_u0E329 cur hD) (fun cur => t2_u1E329 cur hD) (fun cur => t2_l0E329 cur hD)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) N X cur

/-- The jump weight from `c` to `e`: `e^{-λ |e - c|_1 + s (e_y - c_y)}`. -/
noncomputable def jwE329 (c e : G.Block) : ℝ :=
  Real.exp (-0.03 * (bdl1 c e : ℝ) + 0.015 * ((e.2.val : ℝ) - (c.2.val : ℝ)))

theorem jw_eqE329 (c e : G.Block) : jwE329 c e =
    (fun v : ℤ × ℤ => Real.exp (-0.03 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ)))
      ((e.1.val : ℤ) - c.1.val, (e.2.val : ℤ) - c.2.val) := by
  simp only [jwE329, bdl1_eq_natAbs]
  push_cast
  ring_nf

/-- **Jumps with (R)**: over any finite set of target blocks at block distance at least `12`, the jump weights sum to
at most `JbdE329`. -/
theorem jump_leE329 (c : G.Block) (S : Finset G.Block) (hS : ∀ e ∈ S, 12 ≤ G.blockDist c e) :
    ∑ e ∈ S, jwE329 c e ≤ JbdE329 := by
  simp only [jw_eqE329]
  rw [← Finset.sum_image (f := fun v : ℤ × ℤ =>
    Real.exp (-0.03 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ))) (offset_inj c S)]
  refine landing_leE329 _ fun v hv => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
  have h := hS e he
  have e1 := ndist_eq_natAbs c.1.val e.1.val
  have e2 := ndist_eq_natAbs c.2.val e.2.val
  have hd : G.blockDist c e = max (ndist c.1.val e.1.val) (ndist c.2.val e.2.val) := rfl
  simp only
  omega

/-- **Jumps without (R)**: over any finite set of target blocks, the jump weights sum to at most `JFbdE329`. -/
theorem jump_full_leE329 (c : G.Block) (S : Finset G.Block) : ∑ e ∈ S, jwE329 c e ≤ JFbdE329 := by
  simp only [jw_eqE329]
  rw [← Finset.sum_image (f := fun v : ℤ × ℤ =>
    Real.exp (-0.03 * ((v.1.natAbs + v.2.natAbs : ℕ) : ℝ) + 0.015 * (v.2 : ℝ))) (offset_inj c S)]
  exact landing_full_leE329 _

end S3Geom

end QECML
