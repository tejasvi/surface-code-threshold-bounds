import QECML.TwoD.T2Fam
import QECML.TwoD.T2FacE329
import QECML.TwoD.T2FamK2

/-!
# The family factor and the excursion factor at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`

`QECML.TwoD.T2Fam` at `ε = 3.29e-4`, `s = 0.015` (the automata `St4`, `exAut` are those of `T2Fam`).

* `exAut_leE329`: excursion words weigh at most `exValE329`, Bellman values `(B, A1, A2, C) = (0.014188, 0.12669,
  1.1267, 0.0080669)` at `ε = 3.29e-4`.
* `famAutE329`, `famAut_leE329`: family words with one witness mark, moves weighted by `t2g 3.29e-4 0.0315 0.015`; Bellman
  values before the mark `(0.19899, 0.90918, 2.7525, 0.43997)`, after it `(0.45321, 1.8433, 1.8433, 1.5536)`. The
  family factor is `ε · 0.19899`.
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
def exValE329 : St4 → ℝ
  | .B => 0.014188
  | .A1 => 0.12669
  | .A2 => 1.1267
  | .C => 0.0080669

theorem card_S0_leE329 (hD : G.D = 6) (cur : G.Block) :
    ∑ _b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5), (3.29e-4 : ℝ) ≤
      3.29e-4 * 320 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 5) cur
  have hcard : Tbox 6 10 0 = 320 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_10]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

theorem card_S1_leE329 (hD : G.D = 6) (cur : G.Block) :
    ∑ _b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16), (3.29e-4 : ℝ) ≤
      3.29e-4 * 1728 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h1 := card_offsets_le (G := G) G.D (G.D - 1 + 16) cur
  have hcard : Tbox 6 21 0 = 1728 := by
    simp only [Tbox, zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, card_offBox_6_21]
    norm_num
  rw [hD] at h1 ⊢
  exact h1.trans (le_of_eq hcard)

/-- **The excursion factor**: excursion words from any block and state weigh at most `exValE329`. -/
theorem exAut_leE329 (hD : G.D = 6) (N : ℕ) (q : St4) (cur : G.Block) :
    (exAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) 3.29e-4).V N q cur ≤ exValE329 q := by
  refine WAut.V_le _ (fun _ _ _ => by norm_num [exAut]) exValE329 (fun q cur => ?_) (fun q => by cases q <;> norm_num [exValE329]) N q cur
  have hm := st4_moves_le (gm := fun _ _ => (3.29e-4 : ℝ)) (fun _ _ => by norm_num)
    (fun cur => card_S0_leE329 hD cur) (fun cur => card_S1_leE329 hD cur) (fun cur => card_S0_leE329 hD cur) exValE329
    (fun q => by cases q <;> norm_num [exValE329]) q cur
  show (if q = .A2 then (1 : ℝ) else 0) +
    ∑ t : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) q cur t then (3.29e-4 : ℝ) * exValE329 (St4.next q t)
      else 0) ≤ exValE329 q
  cases q with
  | B =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValE329]
  | A1 =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValE329]
  | A2 =>
    simp only [↓reduceIte] at hm ⊢
    have e2 : exValE329 St4.A2 = 1.1267 := rfl
    have e1 : exValE329 St4.B = 0.014188 := rfl
    rw [e2, e1] at hm
    rw [e2]
    linarith
  | C =>
    simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
    refine hm.trans ?_
    norm_num [exValE329]

/-- The mark weights (witness factors), with `y = ε T0`, `z = ε T1` and the excursion value `0.014188`: on-route walks
of at least `2` (`B`), `1` (`A1`, `C`), `0` (`A2`) steps, `Σ_{c ≥ c_min} y^c`, plus an off-route walk of any length
`1 / (1 - y)` times a link `z` times the excursion value. -/
noncomputable def mkWE329 : St4 → ℝ
  | .B => ((3.29e-4 * 320) ^ 2 + 3.29e-4 * 1728 * 0.014188) / (1 - 3.29e-4 * 320)
  | .A1 => (3.29e-4 * 320 + 3.29e-4 * 1728 * 0.014188) / (1 - 3.29e-4 * 320)
  | .A2 => (1 + 3.29e-4 * 1728 * 0.014188) / (1 - 3.29e-4 * 320)
  | .C => (3.29e-4 * 320 + 3.29e-4 * 1728 * 0.014188) / (1 - 3.29e-4 * 320)

/-- Family words with one witness mark (`false` before the mark, `true` after it). -/
noncomputable def famAutE329 (D A0 A1 : ℕ) : WAut G (St4 × Bool) (G.Move ⊕ Unit) where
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
    | _, .inl m => t2g 3.29e-4 0.0315 0.015 cur m
    | (x, _), .inr _ => mkWE329 x
  e := fun q => match q with
    | (.B, true) => 0
    | (_, true) => 1
    | (_, false) => 0

/-- Bellman values of the family automaton. -/
def famValE329 : St4 × Bool → ℝ
  | (.B, false) => 0.19899
  | (.A1, false) => 0.90918
  | (.A2, false) => 2.7525
  | (.C, false) => 0.43997
  | (.B, true) => 0.45321
  | (.A1, true) => 1.8433
  | (.A2, true) => 1.8433
  | (.C, true) => 1.5536

theorem famVal_nonnegE329 (q : St4 × Bool) : 0 ≤ famValE329 q := by
  obtain ⟨x, p⟩ := q
  cases x <;> cases p <;> norm_num [famValE329]

theorem mkW_nonnegE329 (x : St4) : 0 ≤ mkWE329 x := by
  cases x <;> norm_num [mkWE329]

/-- **The family factor**: family words from any block and state weigh at most `famValE329`. -/
theorem famAut_leE329 (hD : G.D = 6) (N : ℕ) (q : St4 × Bool) (cur : G.Block) :
    (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).V N q cur ≤ famValE329 q := by
  refine WAut.V_le _ (fun q cur t => ?_) famValE329 (fun q cur => ?_) famVal_nonnegE329 N q cur
  · obtain ⟨x, p⟩ := q
    rcases t with m | u
    · exact t2g_nonneg (by norm_num) _ _ _ _
    · exact mkW_nonnegE329 x
  · obtain ⟨x, p⟩ := q
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    have hm := st4_moves_le (gm := t2g 3.29e-4 0.0315 0.015) (t2g_nonneg (by norm_num) _ _)
      (fun cur => t2_u0E329 cur hD) (fun cur => t2_u1E329 cur hD) (fun cur => t2_l0E329 cur hD) (fun y => famValE329 (y, p))
      (fun y => famVal_nonnegE329 _) x cur
    have hinl : (∑ m : G.Move, if (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, p) cur (Sum.inl m)
        then (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, p) cur (Sum.inl m) *
          famValE329 ((famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, p) (Sum.inl m)) else 0) =
        ∑ m : G.Move, if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
          t2g 3.29e-4 0.0315 0.015 cur m * famValE329 (St4.next x m, p) else 0 := rfl
    rw [hinl]
    cases p with
    | false =>
      have hinr : (if (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, false) cur
          (Sum.inr default) then (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, false) cur
            (Sum.inr default) * famValE329 ((famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, false)
              (Sum.inr default)) else 0) = mkWE329 x * famValE329 (x, true) :=
        ite_eq_left (show (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, false) cur
          (Sum.inr default) from trivial)
      have he : (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (x, false) = 0 := by
        cases x <;> rfl
      rw [hinr, he, zero_add]
      cases x <;> simp only at hm <;> norm_num [famValE329, mkWE329] at hm ⊢ <;> linarith
    | true =>
      have hinr : (if (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, true) cur
          (Sum.inr default) then (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).g (x, true) cur
            (Sum.inr default) * famValE329 ((famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).nq (x, true)
              (Sum.inr default)) else 0) = 0 :=
        ite_eq_right (show ¬ (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).allowed (x, true) cur
          (Sum.inr default) from fun h => h)
      rw [hinr, add_zero]
      cases x with
      | B =>
        have he : (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.B, true) = 0 := rfl
        rw [he, zero_add]
        simp only at hm
        norm_num [famValE329] at hm ⊢
        linarith
      | A1 =>
        have he : (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.A1, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValE329] at hm ⊢
        linarith
      | A2 =>
        have he : (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.A2, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValE329] at hm ⊢
        linarith
      | C =>
        have he : (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).e (.C, true) = 1 := rfl
        rw [he]
        simp only at hm
        norm_num [famValE329] at hm ⊢
        linarith

end S3Geom

end QECML
