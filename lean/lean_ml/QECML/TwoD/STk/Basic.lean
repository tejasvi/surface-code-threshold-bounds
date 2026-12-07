import QECML.TwoD.STk.Defs

/-!
# Stacked T2*: loop lemmas for assembling the kernel checks

Without Mathlib: the recursor loops `allR`, `sumR` unfold one step at a time, `allR f n = true` says `f k = true` for
every `k < n`, and a statement for all `k < n + 1` follows from the statement for all `k < n` and the case `k = n`
(`forall_lt_succ`), which assembles per-class kernel checks into a bounded `∀`.
-/

namespace QECML

namespace STk

theorem allR_zero (f : Nat → Bool) : allR f 0 = true := rfl

theorem allR_succ (f : Nat → Bool) (n : Nat) : allR f (n + 1) = (allR f n && f n) := rfl

theorem sumR_zero (f : Nat → Nat) : sumR f 0 = 0 := rfl

theorem sumR_succ (f : Nat → Nat) (n : Nat) : sumR f (n + 1) = sumR f n + f n := rfl

/-- `allR f n = true` iff `f k = true` for all `k < n`. -/
theorem allR_iff (f : Nat → Bool) : ∀ n : Nat, allR f n = true ↔ ∀ k, k < n → f k = true
  | 0 => ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | n + 1 => by
    rw [allR_succ, Bool.and_eq_true, allR_iff f n]
    constructor
    · intro ⟨h, hn⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
      · exact h k h'
      · exact h' ▸ hn
    · intro h
      exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩

theorem forall_lt_zero {P : Nat → Prop} : ∀ k, k < 0 → P k := fun k hk => absurd hk (Nat.not_lt_zero k)

/-- A statement for all `k < n + 1` from the statement for all `k < n` and the case `n`. -/
theorem forall_lt_succ {P : Nat → Prop} {n : Nat} (h : ∀ k, k < n → P k) (hn : P n) : ∀ k, k < n + 1 → P k := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
  · exact h k h'
  · exact h' ▸ hn

end STk

end QECML
