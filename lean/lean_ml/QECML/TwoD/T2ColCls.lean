import QECML.TwoD.T2Col

/-!
# Type-dependent levels: value classes, check classes and the bridge to the kernel checks

At the operating point `κ = 3`, `ε_b = 3.29e-4`, a column `x` of a code with `n` block columns has the level numerator
`epsTE x (n - 1 - x)` (`987` in the three columns at each side, `329` in the bulk, `· 10⁻⁶`) and the value class
`clsTE n x = nixTE x (n - 1 - x)`: the distances to the two sides, capped at `30`. Tables of values per class are
packed in 64-bit fields (`lkTE`).

A one-move sum from column `x` over column offsets `|dx| ≤ A ≤ 21` sees, at each in-code offset, a level and a value
class that depend only on the check class `(min x 51, min (n - 1 - x) 51)`. `sumLpTE A cf v a b (2A + 1)` is that sum
at the check class `(a, b)` with the coefficients `cf` in natural numbers, the form the kernel checks.

* `sumLpTE_eq`: the loop is the `Finset.range` sum.
* `epsC_eq_epsTE`: the real level of an in-code column at `κ = 3`.
* `bridgeTE`: a real one-move column sum (coefficients `c dx ≤ cf_j / Qc`) is at most `sumLpTE / (Qc · 10⁶)` at the
  check class of the current column.
-/

open Finset Classical

namespace QECML

namespace S3Geom

/-- The 64-bit field `i` of a packed table. -/
def lkTE (pk i : ℕ) : ℕ := (pk >>> (64 * i)) % 18446744073709551616

/-- The level numerator (`· 10⁻⁶`) of a column at distances `a`, `b` from the two sides. -/
def epsTE (a b : ℕ) : ℕ := if a < 3 ∨ b < 3 then 987 else 329

/-- The value class index of a column at distances `a`, `b` from the two sides. -/
def nixTE (a b : ℕ) : ℕ := min a 30 * 31 + min b 30

/-- **Neighbour sums at a check class** `(a, b)`, as a loop over `j < k`: the in-code column offsets `j - A` contribute
the coefficient `cf j` times the neighbour's level numerator times `v` at the neighbour's value class. -/
def sumLpTE (A cf : ℕ) (v : ℕ → ℕ) (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sumLpTE A cf v a b j +
      if A ≤ a + j ∧ j ≤ b + A then lkTE cf j * epsTE (a + j - A) (b + A - j) * v (nixTE (a + j - A) (b + A - j)) else 0

theorem sumLpTE_eq (A cf : ℕ) (v : ℕ → ℕ) (a b : ℕ) : ∀ k : ℕ, sumLpTE A cf v a b k = ∑ j ∈ range k,
    (if A ≤ a + j ∧ j ≤ b + A then lkTE cf j * epsTE (a + j - A) (b + A - j) * v (nixTE (a + j - A) (b + A - j))
      else 0)
  | 0 => rfl
  | k + 1 => by rw [sumLpTE, sumLpTE_eq A cf v a b k, Finset.sum_range_succ]

/-- The value class of column `x` of a code with `n` block columns. -/
def clsTE (n x : ℕ) : ℕ := nixTE x (n - 1 - x)

/-- The level of an in-code column at `κ = 3`, `ε_b = 3.29e-4`. -/
theorem epsC_eq_epsTE {n : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < n) :
    epsC n 3 3.29e-4 x = (epsTE x.toNat (n - 1 - x.toNat) : ℝ) / 1000000 := by
  have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  unfold epsC epsTE
  by_cases h : x.toNat < 3 ∨ n - 1 - x.toNat < 3
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    norm_num
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    norm_num

theorem epsTE_pos (a b : ℕ) : 0 < epsTE a b := by
  unfold epsTE
  split_ifs <;> norm_num

/-- The class index of a column is that of its check class. -/
theorem clsTE_check (n x : ℕ) : clsTE n x = nixTE (min x 51) (min (n - 1 - x) 51) := by
  unfold clsTE nixTE
  omega

/-- **The bridge**: a real one-move sum over the in-code column offsets `|dx| ≤ A` from column `x`, with coefficients
`c dx ≤ cf_{dx + A} / Qc`, levels `epsC` and values `v` at the value classes, is at most the kernel's natural-number
sum at the check class of `x`, divided by `Qc · 10⁶`. -/
theorem bridgeTE {A : ℕ} (hA : A ≤ 21) (cf : ℕ) {c : ℤ → ℝ} {Qc : ℝ} (hQ : 0 < Qc)
    (hc : ∀ j < 2 * A + 1, c ((j : ℤ) - A) ≤ (lkTE cf j : ℝ) / Qc) (v : ℕ → ℕ) {n x : ℕ} (hx : x < n) :
    ∑ dx ∈ Icc (-(A : ℤ)) A, (if 0 ≤ (x : ℤ) + dx ∧ (x : ℤ) + dx < n then
      c dx * (epsC n 3 3.29e-4 ((x : ℤ) + dx) * (v (clsTE n ((x : ℤ) + dx).toNat) : ℝ)) else 0) ≤
    (sumLpTE A cf v (min x 51) (min (n - 1 - x) 51) (2 * A + 1) : ℝ) / (Qc * 1000000) := by
  have hQ' : 0 < Qc * 1000000 := mul_pos hQ (by norm_num)
  rw [sumLpTE_eq, Nat.cast_sum, Finset.sum_div]
  have himg : Icc (-(A : ℤ)) A = (range (2 * A + 1)).image (fun j : ℕ => (j : ℤ) - A) := by
    ext dx
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(dx + A).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun j _ j' _ h => by simpa using h)]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j < 2 * A + 1 := Finset.mem_range.1 hj
  by_cases hin : 0 ≤ (x : ℤ) + ((j : ℤ) - A) ∧ (x : ℤ) + ((j : ℤ) - A) < n
  · rw [ite_eq_left hin]
    have hcond : A ≤ min x 51 + j ∧ j ≤ min (n - 1 - x) 51 + A := by omega
    rw [ite_eq_left hcond, epsC_eq_epsTE hin.1 hin.2]
    have ht : (((x : ℤ) + ((j : ℤ) - A)).toNat : ℤ) = (x : ℤ) + ((j : ℤ) - A) := Int.toNat_of_nonneg hin.1
    generalize ((x : ℤ) + ((j : ℤ) - A)).toNat = t at ht ⊢
    have hE : epsTE t (n - 1 - t) = epsTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) := by
      unfold epsTE
      by_cases h1 : t < 3 ∨ n - 1 - t < 3
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have hN : clsTE n t = nixTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) := by
      unfold clsTE nixTE
      omega
    rw [hE, hN]
    have he0 : (0 : ℝ) ≤ (epsTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) : ℝ) / 1000000 *
        (v (nixTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j)) : ℝ) := by positivity
    calc c ((j : ℤ) - A) * ((epsTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) : ℝ) / 1000000 *
          (v (nixTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j)) : ℝ))
        ≤ (lkTE cf j : ℝ) / Qc * ((epsTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) : ℝ) / 1000000 *
          (v (nixTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j)) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hc j hj') he0
      _ = ((lkTE cf j * epsTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j) *
            v (nixTE (min x 51 + j - A) (min (n - 1 - x) 51 + A - j)) : ℕ) : ℝ) / (Qc * 1000000) := by
          push_cast
          field_simp
  · rw [ite_eq_right hin]
    exact div_nonneg (Nat.cast_nonneg _) hQ'.le

end S3Geom

end QECML
