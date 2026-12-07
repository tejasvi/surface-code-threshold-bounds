import QECML.TwoD.STk.Basic
import QECML.TwoD.T2Col

/-!
# Stacked T2*: the kernel checkers as statements

The recursor loops of `QECML.TwoD.STk.Defs` as `Finset.range` sums, its branch functions as `min` and `if`, and the
checkers `chkTW`, `chkTQ`, `chkAB`, `chkU`, `chkLe` as natural-number inequalities.
-/

open Finset

namespace QECML

namespace STk

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := Bool.eq_iff_iff.2 (by simp [Nat.blt_eq])

theorem sumR_eq (f : ℕ → ℕ) : ∀ n, sumR f n = ∑ k ∈ range n, f k
  | 0 => rfl
  | n + 1 => by rw [sumR_succ, sumR_eq f n, Finset.sum_range_succ]

theorem mn_eq (a k : ℕ) : mn a k = min a k := by
  unfold mn
  rw [ble_dec, Bool.cond_decide]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (by omega)).symm

theorem epsN_eq (a b : ℕ) : epsN a b = if a < 3 ∨ b < 3 then 1738 else 362 := by
  unfold epsN
  rw [blt_dec, blt_dec, ← Bool.decide_or, Bool.cond_decide]

theorem vix_eq (a b : ℕ) : vix a b = min a 50 * 51 + min b 50 := by
  unfold vix
  rw [mn_eq, mn_eq]

theorem six_eq (a b : ℕ) : six a b = min a 60 * 61 + min b 60 := by
  unfold six
  rw [mn_eq, mn_eq]

theorem inB0_eq (p q : ℕ) : inB0 p q = decide (¬ (5 ≤ p ∧ p ≤ 15 ∧ 5 ≤ q ∧ q ≤ 15)) := by
  unfold inB0
  simp only [ble_dec, ← Bool.decide_and, ← decide_not, and_assoc]

theorem inCode_eq (a b p : ℕ) : inCode a b p = decide (10 ≤ a + p ∧ p ≤ b + 10) := by
  unfold inCode
  simp only [ble_dec, ← Bool.decide_and]

theorem inBox_eq (i p : ℕ) : inBox i p = decide (10 ≤ i + p ∧ i + p ≤ 32) := by
  unfold inBox
  simp only [ble_dec, ← Bool.decide_and]

/-- The walk term in `if` form. -/
theorem tW_eq (tw w0 : ℕ → ℕ) (a b i j p q : ℕ) :
    tW tw w0 a b i j p q =
      if ¬ (5 ≤ p ∧ p ≤ 15 ∧ 5 ≤ q ∧ q ≤ 15) ∧ (10 ≤ a + p ∧ p ≤ b + 10) then
        epsN (a + p - 10) (b + 10 - p) *
          (if (10 ≤ i + p ∧ i + p ≤ 32) ∧ (10 ≤ j + q ∧ j + q ≤ 32) then
            lk (tw (vix (a + p - 10) (b + 10 - p))) ((i + p - 10) * 23 + (j + q - 10) + 1)
          else w0 (vix (a + p - 10) (b + 10 - p)))
      else 0 := by
  unfold tW
  rw [inB0_eq, inCode_eq, inBox_eq, inBox_eq, ← Bool.decide_and, ← Bool.decide_and, Bool.cond_decide, Bool.cond_decide]

/-- The tilted step term in `if` form. -/
theorem tQ_eq (tq qf : ℕ → ℕ) (tn a b i j p q : ℕ) :
    tQ tq qf tn a b i j p q =
      if ¬ (5 ≤ p ∧ p ≤ 15 ∧ 5 ≤ q ∧ q ≤ 15) ∧ (10 ≤ a + p ∧ p ≤ b + 10) then
        epsN (a + p - 10) (b + 10 - p) * lk tn (p * 21 + q) *
          (if (10 ≤ i + p ∧ i + p ≤ 32) ∧ (10 ≤ j + q ∧ j + q ≤ 32) then
            lk (tq (vix (a + p - 10) (b + 10 - p))) ((i + p - 10) * 23 + (j + q - 10) + 1)
          else qf (vix (a + p - 10) (b + 10 - p)))
      else 0 := by
  unfold tQ
  rw [inB0_eq, inCode_eq, inBox_eq, inBox_eq, ← Bool.decide_and, ← Bool.decide_and, Bool.cond_decide, Bool.cond_decide]

theorem sumW_eq (tw w0 : ℕ → ℕ) (a b i j : ℕ) :
    sumW tw w0 a b i j = ∑ p ∈ range 21, ∑ q ∈ range 21, tW tw w0 a b i j p q := by
  unfold sumW
  rw [sumR_eq]
  exact Finset.sum_congr rfl fun p _ => sumR_eq _ 21

theorem sumQ_eq (tq qf : ℕ → ℕ) (tn a b i j : ℕ) :
    sumQ tq qf tn a b i j = ∑ p ∈ range 21, ∑ q ∈ range 21, tQ tq qf tn a b i j p q := by
  unfold sumQ
  rw [sumR_eq]
  exact Finset.sum_congr rfl fun p _ => sumR_eq _ 21

theorem sumC_eq (A cf : ℕ) (v : ℕ → ℕ) (a b : ℕ) :
    sumC A cf v a b = ∑ k ∈ range (2 * A + 1), (if A ≤ a + k ∧ k ≤ b + A then
      lk cf k * epsN (a + k - A) (b + A - k) * v (vix (a + k - A) (b + A - k)) else 0) := by
  unfold sumC
  rw [sumR_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ble_dec, ble_dec, ← Bool.decide_and, Bool.cond_decide]

/-- The walk check as inequalities. -/
theorem chkTW_spec {tw w0 lx : ℕ → ℕ} {a b : ℕ} (h : chkTW tw w0 lx a b = true) :
    ∀ i, i < 23 → ∀ j, j < 23 → sumW tw w0 a b i j + lx (six a b) ≤ 1000000 * lk (tw (vix a b)) (i * 23 + j + 1) := by
  intro i hi j hj
  have h1 := (allR_iff _ 23).1 h i hi
  have h2 := (allR_iff _ 23).1 h1 j hj
  exact Nat.le_of_ble_eq_true h2

/-- The step-state check as inequalities. -/
theorem chkTQ_spec {tw tq qf pa l1 : ℕ → ℕ} {tn a b : ℕ} (h : chkTQ tw tq qf pa l1 tn a b = true) :
    ∀ i, i < 23 → ∀ j, j < 23 →
      1000000 * lk (tw (vix a b)) (i * 23 + j + 1) * pa (vix a b) + sumQ tq qf tn a b i j + l1 (six a b) ≤
        1000000000000000000 * lk (tq (vix a b)) (i * 23 + j + 1) := by
  intro i hi j hj
  have h1 := (allR_iff _ 23).1 h i hi
  have h2 := (allR_iff _ 23).1 h1 j hj
  exact Nat.le_of_ble_eq_true h2

/-- The root check as an inequality. -/
theorem chkAB_spec {tw tq qf pb pc ab l1 : ℕ → ℕ} {tn n0 a b : ℕ}
    (h : chkAB tw tq qf pb pc ab l1 tn n0 a b = true) :
    1000000000000 * lk (tw (vix a b)) 265 * pb (vix a b) + 1000000 * sumQ tq qf tn a b 11 11 +
      1000000 * pc (vix a b) * sumW tw (fun _ => 0) a b 11 11 + l1 (six a b) * sumC 10 n0 (fun _ => 1) a b ≤
      1000000000000000000000000 * ab (vix a b) :=
  Nat.le_of_ble_eq_true h

/-- The untracked checks as inequalities. -/
theorem chkU_spec {xb xa1 xa2 xc w0 pb pa pc qf ab lx l1 : ℕ → ℕ} {n0 n1 t0 t1 a b : ℕ}
    (h : chkU xb xa1 xa2 xc w0 pb pa pc qf ab lx l1 n0 n1 t0 t1 a b = true) :
    sumC 10 n0 xa1 a b + sumC 10 n0 (fun _ => 1) a b * xc (vix a b) ≤ 1000000 * xb (vix a b) ∧
    sumC 10 n0 xa2 a b + sumC 21 n1 xb a b ≤ 1000000 * xa1 (vix a b) ∧
    1000000000000000000 + sumC 10 n0 xa2 a b + sumC 21 n1 xb a b ≤ 1000000 * xa2 (vix a b) ∧
    sumC 21 n1 xb a b ≤ 1000000 * xc (vix a b) ∧
    1000000000000000000 + sumC 10 n0 w0 a b + sumC 21 n1 xb a b ≤ 1000000 * w0 (vix a b) ∧
    sumC 10 t0 pa a b + 1000000000000 * sumC 10 n0 (fun _ => 1) a b * pc (vix a b) ≤
      1000000000000000000 * pb (vix a b) ∧
    1000000000000000000000000000000 + sumC 10 t0 pa a b + sumC 21 t1 pb a b ≤ 1000000000000000000 * pa (vix a b) ∧
    1000000000000000000000000000000 + sumC 21 t1 pb a b ≤ 1000000000000000000 * pc (vix a b) ∧
    1000000 * w0 (vix a b) * pa (vix a b) + sumC 10 t0 qf a b + l1 (six a b) ≤ 1000000000000000000 * qf (vix a b) ∧
    sumC 21 n1 xb a b ≤ lx (six a b) ∧
    sumC 21 t1 ab a b ≤ l1 (six a b) := by
  unfold chkU at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6, Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8,
    Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10, Nat.le_of_ble_eq_true h11⟩

/-- The bound check as inequalities. -/
theorem chkLe_spec {tw tq w0 qf : ℕ → ℕ} {c : ℕ} (h : chkLe tw tq w0 qf c = true) :
    ∀ k, k < 529 → lk (tw c) (k + 1) ≤ w0 c ∧ lk (tq c) (k + 1) ≤ qf c := by
  intro k hk
  have h1 := (allR_iff _ 529).1 h k hk
  simp only [Bool.and_eq_true] at h1
  exact ⟨Nat.le_of_ble_eq_true h1.1, Nat.le_of_ble_eq_true h1.2⟩

end STk

end QECML
