import QECML.TwoD.T2Fam
import QECML.TwoD.T2FacK2

/-!
# The family factor and the excursion factor at `(D, a0, a1) = (6, 5, 16)`, `ε = 3e-4`

`QECML.TwoD.T2Fam` at the parameters of the q = 0.102 certificate (the automata `St4`, `exAut` are those of `T2Fam`).

* `exAut_leK2`: excursion words weigh at most `exValK2`, Bellman values `(B, A1, A2, C) = (0.011402, 0.11275,
  1.1128, 0.0059208)` at `ε = 3e-4`.
* `famAutK2`, `famAut_leK2`: family words with one witness mark, moves weighted by `t2g 3e-4 0.0336 0.02`; Bellman
  values before the mark `(0.14839, 0.73619, 2.4651, 0.34307)`, after it `(0.39696, 1.7289, 1.7289, 1.4734)`. The
  family factor is `ε · 0.14839`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

section Moves

variable {D A0 A1 : ℕ} {gm : G.Block → G.Move → ℝ} {u0 u1 l0 : ℝ} (hg : ∀ cur m, 0 ≤ gm cur m)
  (hu0 : ∀ cur : G.Block, ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
    gm cur (.step b) ≤ u0)
  (hu1 : ∀ cur : G.Block, ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1),
    gm cur (.link b) ≤ u1)
  (hl0 : ∀ cur : G.Block, ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
    gm cur (.leaf b) ≤ l0)

include hg hu0 hu1 hl0

end Moves

/-- Bellman values of the excursion automaton. -/
def exValK2 : St4 → ℝ
  | .B => 0.011402
  | .A1 => 0.11275
  | .A2 => 1.1128
  | .C => 0.0059208

theorem card_S0_leK2 (hD : G.D = 6) (cur : G.Block) :
    ∑ _b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5), (3e-4 : ℝ) ≤
      3e-4 * 320 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
  have hcard : Tbox 6 10 0 = 320 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_10]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

theorem card_S1_leK2 (hD : G.D = 6) (cur : G.Block) :
    ∑ _b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16), (3e-4 : ℝ) ≤
      3e-4 * 1728 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 16) cur
  have hcard : Tbox 6 21 0 = 1728 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_21]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

/-- **The excursion factor**: excursion words from any block and state weigh at most `exValK2`. -/
theorem exAut_leK2 (hD : G.D = 6) (N : ℕ) (q : St4) (cur : G.Block) :
    (exAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) 3e-4).V N q cur ≤ exValK2 q := by
  refine WAut.V_le _ (fun _ _ _ => by norm_num [exAut]) exValK2 (fun q cur => ?_) (fun q => by cases q <;> norm_num [exValK2]) N q cur
  have hm := st4_moves_le (gm := fun _ _ => (3e-4 : ℝ)) (fun _ _ => by norm_num)
    (fun cur => card_S0_leK2 hD cur) (fun cur => card_S1_leK2 hD cur) (fun cur => card_S0_leK2 hD cur) exValK2
    (fun q => by cases q <;> norm_num [exValK2]) q cur
  show (if q = .A2 then (1 : ℝ) else 0) +
    ∑ t : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) q cur t then (3e-4 : ℝ) * exValK2 (St4.next q t)
      else 0) ≤ exValK2 q
  cases q with
  | B =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValK2]
  | A1 =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValK2]
  | A2 =>
    simp only [↓reduceIte] at hm ⊢
    have e2 : exValK2 St4.A2 = 1.1128 := rfl
    have e1 : exValK2 St4.B = 0.011402 := rfl
    rw [e2, e1] at hm
    rw [e2]
    linarith
  | C =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValK2]

/-- The mark weights (witness factors), with `y = ε T0`, `z = ε T1` and the excursion value `0.011402`: on-route walks
of at least `2` (`B`), `1` (`A1`, `C`), `0` (`A2`) steps, `Σ_{c ≥ c_min} y^c`, plus an off-route walk of any length
`1 / (1 - y)` times a link `z` times the excursion value. -/
noncomputable def mkWK2 : St4 → ℝ
  | .B => ((3e-4 * 320) ^ 2 + 3e-4 * 1728 * 0.011402) / (1 - 3e-4 * 320)
  | .A1 => (3e-4 * 320 + 3e-4 * 1728 * 0.011402) / (1 - 3e-4 * 320)
  | .A2 => (1 + 3e-4 * 1728 * 0.011402) / (1 - 3e-4 * 320)
  | .C => (3e-4 * 320 + 3e-4 * 1728 * 0.011402) / (1 - 3e-4 * 320)

/-- Family words with one witness mark (`false` before the mark, `true` after it). -/
noncomputable def famAutK2 (D A0 A1 : ℕ) : WAut G (St4 × Bool) (G.Move ⊕ Unit) where
  allowed := fun q cur t => match q, t with
    | (x, _), .inl m => St4.allowed D A0 A1 x cur m
    | (_, false), .inr _ => True
    | (_, true), .inr _ => False
  nq := fun q t => match q, t with
    | (x, p), .inl m => (St4.next x m, p)
    | (x, _), .inr _ => (x, true)
  nb := fun cur t => match t with
    | .inl m => nextBlk cur m
    | .inr _ => cur
  g := fun q cur t => match q, t with
    | _, .inl m => t2g 3e-4 0.0336 0.02 cur m
    | (x, _), .inr _ => mkWK2 x
  e := fun q => match q with
    | (.B, true) => 0
    | (_, true) => 1
    | (_, false) => 0

/-- Bellman values of the family automaton. -/
def famValK2 : St4 × Bool → ℝ
  | (.B, false) => 0.14839
  | (.A1, false) => 0.73619
  | (.A2, false) => 2.4651
  | (.C, false) => 0.34307
  | (.B, true) => 0.39696
  | (.A1, true) => 1.7289
  | (.A2, true) => 1.7289
  | (.C, true) => 1.4734

theorem famVal_nonnegK2 (q : St4 × Bool) : 0 ≤ famValK2 q := by
  obtain ⟨x, p⟩ := q
  cases x <;> cases p <;> norm_num [famValK2]

theorem mkW_nonnegK2 (x : St4) : 0 ≤ mkWK2 x := by
  cases x <;> norm_num [mkWK2]

/-- **The family factor**: family words from any block and state weigh at most `famValK2`. -/
theorem famAut_leK2 (hD : G.D = 6) (N : ℕ) (q : St4 × Bool) (cur : G.Block) :
    (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).V N q cur ≤ famValK2 q := by
  refine WAut.V_le _ (fun q cur t => ?_) famValK2 (fun q cur => ?_) famVal_nonnegK2 N q cur
  · obtain ⟨x, p⟩ := q
    rcases t with m | u
    · exact t2g_nonneg (by norm_num) _ _ _ _
    · exact mkW_nonnegK2 x
  · obtain ⟨x, p⟩ := q
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hm := st4_moves_le (gm := t2g 3e-4 0.0336 0.02) (t2g_nonneg (by norm_num) _ _)
      (fun cur => t2_u0K2 cur hD) (fun cur => t2_u1K2 cur hD) (fun cur => t2_l0K2 cur hD) (fun y => famValK2 (y, p))
      (fun y => famVal_nonnegK2 _) x cur
    have hinl : (∑ m : G.Move, if (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, p) cur (Sum.inl m)
        then (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, p) cur (Sum.inl m) *
          famValK2 ((famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, p) (Sum.inl m)) else 0) =
        ∑ m : G.Move, if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
          t2g 3e-4 0.0336 0.02 cur m * famValK2 (St4.next x m, p) else 0 := rfl
    rw [hinl]
    cases p with
    | false =>
      have hinr : (if (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, false) cur
          (Sum.inr default) then (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, false) cur
            (Sum.inr default) * famValK2 ((famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, false)
              (Sum.inr default)) else 0) = mkWK2 x * famValK2 (x, true) :=
        ite_eq_left (show (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, false) cur
          (Sum.inr default) from trivial)
      have he : (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (x, false) = 0 := by
        cases x <;> rfl
      rw [hinr, he, zero_add]
      cases x <;> simp only at hm <;> norm_num [famValK2, mkWK2] at hm ⊢ <;> linarith
    | true =>
      have hinr : (if (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, true) cur
          (Sum.inr default) then (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, true) cur
            (Sum.inr default) * famValK2 ((famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, true)
              (Sum.inr default)) else 0) = 0 :=
        ite_eq_right (show ¬ (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, true) cur
          (Sum.inr default) from fun h => h)
      rw [hinr, add_zero]
      cases x with
      | B =>
        have he : (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.B, true) = 0 := rfl
        rw [he, zero_add]
        simp only at hm
        norm_num [famValK2] at hm ⊢
        linarith
      | A1 =>
        have he : (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.A1, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValK2] at hm ⊢
        linarith
      | A2 =>
        have he : (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.A2, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValK2] at hm ⊢
        linarith
      | C =>
        have he : (famAutK2 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.C, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValK2] at hm ⊢
        linarith

end S3Geom

end QECML
