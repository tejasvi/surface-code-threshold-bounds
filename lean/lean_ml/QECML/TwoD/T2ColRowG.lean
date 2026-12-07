import QECML.TwoD.T2ColRow

/-!
# Type-dependent levels: row sums for any class-determined column value

`QECML.TwoD.T2ColRow` for a general column value `ε(x) · V(class x) / S` (`V` a table of natural numbers by value
class, `S` its scale), from the kernel checks of `V` in the forms of `T2ColRowChk` taken as hypotheses
(`RowChecks V`, `RowChecksF V`). Used for the top part of the chain (`V = QA`, the route words with any ending).

* `rowsumG`, `rowsum_fullG`: over any finite set of landing blocks at block distance `≥ 12` from the exit (resp. any
  finite set), the jump weight times the column value sums to at most `h_B · JbdE329` (resp. `h_B · JFbdE329`),
  `h_B = ε_b V(30, 30) / S`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The column value numerator `ε(x) · V(class x)` of column `x` of a code with `n` columns. -/
def hNatG (V : ℕ → ℕ) (n x : ℕ) : ℕ := epsTE x (n - 1 - x) * V (nixTE x (n - 1 - x))

/-- The bulk column value numerator. -/
def hBNG (V : ℕ → ℕ) : ℕ := 329 * V (nixTE 30 30)

/-- The positive parts of the one-sided excesses. -/
def dLNG (V : ℕ → ℕ) (a : ℕ) : ℕ := epsTE a 30 * V (nixTE a 30) - hBNG V

def dRNG (V : ℕ → ℕ) (b : ℕ) : ℕ := epsTE 30 b * V (nixTE 30 b) - hBNG V

/-- The column value. -/
noncomputable def hcolG (V : ℕ → ℕ) (S : ℝ) (n x : ℕ) : ℝ := (hNatG V n x : ℝ) / S

/-- The bulk column value. -/
noncomputable def hBG (V : ℕ → ℕ) (S : ℝ) : ℝ := (hBNG V : ℝ) / S

/-- The kernel checks of a column table for jumps with `(R)`: every exit of every code with fewer than 60 columns
(`K1`), the near-edge inequality of each side at exit distances `d < 41` (`K2`), the tail bracket (`K3`). -/
structure RowChecks (V : ℕ → ℕ) : Prop where
  k1 : ∀ n : ℕ, n < 60 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, lkTE pkJQTE (x - z + (z - x)) * hNatG V n x ≤ hBNG V * JLTE
  k2L : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJQTE u +
    ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dLNG V a ≤ hBNG V * JHLTE
  k2R : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJQTE u +
    ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dRNG V a ≤ hBNG V * JHLTE
  k3L : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dLNG V a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329))
  k3R : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dRNG V a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329))

/-- The kernel checks of a column table for exempt jumps. -/
structure RowChecksF (V : ℕ → ℕ) : Prop where
  k1 : ∀ n : ℕ, n < 60 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, lkTE pkJFQTE (x - z + (z - x)) * hNatG V n x ≤ hBNG V * JFLTE
  k2L : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJFQTE u +
    ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dLNG V a ≤ hBNG V * JHFLTE
  k2R : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJFQTE u +
    ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dRNG V a ≤ hBNG V * JHFLTE
  k3L : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dLNG V a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329))
  k3R : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dRNG V a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329))

variable (V : ℕ → ℕ) {S : ℝ}

theorem hcolG_nonneg (hS : 0 < S) (n x : ℕ) : 0 ≤ hcolG V S n x := by
  unfold hcolG
  exact div_nonneg (Nat.cast_nonneg _) hS.le

theorem hBG_nonneg (hS : 0 < S) : 0 ≤ hBG V S := by
  unfold hBG
  exact div_nonneg (Nat.cast_nonneg _) hS.le

/-- In a code with at least 60 columns: the column value is the bulk value plus the excess of the side zone. -/
theorem hcol_wideG (hS : 0 < S) {n x : ℕ} (hn : 60 ≤ n) (hx : x < n) :
    hcolG V S n x ≤ hBG V S + (if x < 30 then (dLNG V x : ℝ) / S else 0) +
      (if n - 30 ≤ x then (dRNG V (n - 1 - x) : ℝ) / S else 0) := by
  unfold hcolG hBG
  by_cases hl : x < 30
  · rw [ite_eq_left hl, ite_eq_right (by omega), add_zero]
    have he : epsTE x (n - 1 - x) = epsTE x 30 := by
      unfold epsTE
      by_cases h3 : x < 3
      · rw [ite_eq_left (Or.inl h3), ite_eq_left (Or.inl h3)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hN : nixTE x (n - 1 - x) = nixTE x 30 := by
      unfold nixTE
      omega
    have hk : hNatG V n x ≤ hBNG V + dLNG V x := by
      unfold hNatG dLNG
      rw [he, hN]
      omega
    have hk' := nat_le_real hk
    push_cast at hk'
    rw [← add_div]
    exact div_le_div_of_nonneg_right hk' hS.le
  · rw [ite_eq_right hl, add_zero]
    by_cases hr : n - 30 ≤ x
    · rw [ite_eq_left hr]
      have he : epsTE x (n - 1 - x) = epsTE 30 (n - 1 - x) := by
        unfold epsTE
        by_cases h3 : n - 1 - x < 3
        · rw [ite_eq_left (Or.inr h3), ite_eq_left (Or.inr h3)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hN : nixTE x (n - 1 - x) = nixTE 30 (n - 1 - x) := by
        unfold nixTE
        omega
      have hk : hNatG V n x ≤ hBNG V + dRNG V (n - 1 - x) := by
        unfold hNatG dRNG
        rw [he, hN]
        omega
      have hk' := nat_le_real hk
      push_cast at hk'
      rw [← add_div]
      exact div_le_div_of_nonneg_right hk' hS.le
    · rw [ite_eq_right hr, add_zero]
      have hk : hNatG V n x = hBNG V := by
        unfold hNatG hBNG epsTE
        rw [ite_eq_right (by omega), show nixTE x (n - 1 - x) = nixTE 30 30 by unfold nixTE; omega]
      rw [hk]

/-- **One side of a wide code** (generic column value, jumps with `(R)`). -/
theorem side_G (hS : 0 < S) (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJQTE u +
      ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dN a ≤ hBNG V * JHLTE)
    (hK3 : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dN a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329)))
    (d : ℕ) :
    hBG V S * ∑ u ∈ range (d + 1), JqE u + ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
      hBG V S * JhalfE := by
  have hB0 := hBG_nonneg V hS
  by_cases hd : d < 41
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JqE u ≤ (∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JqE_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
        (∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JqE_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hS.le
      calc JqE (a - d + (d - a)) * ((dN a : ℝ) / S)
          ≤ (lkTE pkJQTE (a - d + (d - a)) : ℝ) / 1000000000000 * ((dN a : ℝ) / S) :=
            mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by
            field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hB0
    have h5 := mul_le_mul_of_nonneg_left jhalf_lowTE hB0
    have h6 : hBG V S * ((∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) ≤
        hBG V S * ((JHLTE : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      have := div_le_div_of_nonneg_right hk hS'.le
      unfold hBG
      calc _ = ((hBNG V : ℝ) * ∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ) +
            ∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
            field_simp
        _ ≤ ((hBNG V : ℝ) * (JHLTE : ℝ)) / (1000000000000 * S) := this
        _ = _ := by
            field_simp
    linarith
  · have hh := half_eq d (by omega)
    have hEL : ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) =
        (qUpE329 : ℝ) ^ (d - 29) * totE * ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JqE
      rw [ite_eq_left (by omega), show ((a : ℤ) - d).natAbs = (d - 29) + (29 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hk' : ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / S) ≤
        hBG V S * ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ))) := by
      have := div_le_div_of_nonneg_right hk hS.le
      unfold hBG
      rw [Finset.sum_div] at this
      calc _ = ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * (dN a : ℝ) / S :=
            Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hpos : (0 : ℝ) ≤ (qUpE329 : ℝ) ^ (d - 29) * totE := mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg
    have hm := mul_le_mul_of_nonneg_left hk' hpos
    have hpow : (qUpE329 : ℝ) ^ (d - 29) * (qUpE329 : ℝ) ^ 30 = (qUpE329 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
    have key : (qUpE329 : ℝ) ^ (d - 29) * totE * (hBG V S * ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ)))) =
        hBG V S * ((qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ))) := by
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JqE u = JhalfE - (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-- **One side of a wide code** (generic column value, exempt jumps). -/
theorem side_FG (hS : 0 < S) (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 41 → hBNG V * ∑ u ∈ range (d + 1), lkTE pkJFQTE u +
      ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dN a ≤ hBNG V * JHFLTE)
    (hK3 : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * (dN a : ℚ) ≤ (hBNG V : ℚ) * (qUpE329 ^ 30 / (1 - qUpE329)))
    (d : ℕ) :
    hBG V S * ∑ u ∈ range (d + 1), JfE u + ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
      hBG V S * JhalfFE := by
  have hB0 := hBG_nonneg V hS
  by_cases hd : d < 41
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JfE u ≤ (∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JfE_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
        (∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JfE_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hS.le
      calc JfE (a - d + (d - a)) * ((dN a : ℝ) / S)
          ≤ (lkTE pkJFQTE (a - d + (d - a)) : ℝ) / 1000000000000 * ((dN a : ℝ) / S) :=
            mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by
            field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hB0
    have h5 := mul_le_mul_of_nonneg_left jhalff_lowTE hB0
    have h6 : hBG V S * ((∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) ≤
        hBG V S * ((JHFLTE : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      have := div_le_div_of_nonneg_right hk hS'.le
      unfold hBG
      calc _ = ((hBNG V : ℝ) * ∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ) +
            ∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
            field_simp
        _ ≤ ((hBNG V : ℝ) * (JHFLTE : ℝ)) / (1000000000000 * S) := this
        _ = _ := by
            field_simp
    linarith
  · have hh := halfF_eq d
    have hEL : ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) =
        (qUpE329 : ℝ) ^ (d - 29) * totE * ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JfE
      rw [show ((a : ℤ) - d).natAbs = (d - 29) + (29 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hk' : ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / S) ≤
        hBG V S * ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ))) := by
      have := div_le_div_of_nonneg_right hk hS.le
      unfold hBG
      rw [Finset.sum_div] at this
      calc _ = ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * (dN a : ℝ) / S :=
            Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hpos : (0 : ℝ) ≤ (qUpE329 : ℝ) ^ (d - 29) * totE := mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg
    have hm := mul_le_mul_of_nonneg_left hk' hpos
    have hpow : (qUpE329 : ℝ) ^ (d - 29) * (qUpE329 : ℝ) ^ 30 = (qUpE329 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
    have key : (qUpE329 : ℝ) ^ (d - 29) * totE * (hBG V S * ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ)))) =
        hBG V S * ((qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ))) := by
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JfE u = JhalfFE - (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-- The column sum of a wide code against its side zones (generic column value). -/
theorem wide_splitG (hS : 0 < S) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {n z : ℕ} (hn : 60 ≤ n) (hz : z < n) :
    ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolG V S n x ≤
      hBG V S * (∑ u ∈ range (z + 1), f u + ∑ u ∈ range (n - 1 - z + 1), f u - f 0) +
      ∑ a ∈ range 30, f ((a : ℤ) - z).natAbs * ((dLNG V a : ℝ) / S) +
      ∑ b ∈ range 30, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNG V b : ℝ) / S) := by
  have hstep : ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolG V S n x ≤
      hBG V S * ∑ x ∈ range n, f ((x : ℤ) - z).natAbs +
      ∑ x ∈ range n, (if x < 30 then f ((x : ℤ) - z).natAbs * ((dLNG V x : ℝ) / S) else 0) +
      ∑ x ∈ range n, (if n - 30 ≤ x then f ((x : ℤ) - z).natAbs * ((dRNG V (n - 1 - x) : ℝ) / S) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hcol_wideG V hS hn (Finset.mem_range.1 hx)) (hf ((x : ℤ) - z).natAbs)
    refine h.trans (le_of_eq ?_)
    split_ifs <;> ring
  have hL := sum_zoneL (fun a => f ((a : ℤ) - z).natAbs * ((dLNG V a : ℝ) / S)) (by omega : 30 ≤ n)
  have hR : ∑ x ∈ range n, (if n - 30 ≤ x then f ((x : ℤ) - z).natAbs * ((dRNG V (n - 1 - x) : ℝ) / S) else 0) =
      ∑ b ∈ range 30, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNG V b : ℝ) / S) := by
    rw [← sum_zoneR (fun b => f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNG V b : ℝ) / S)) (by omega : 30 ≤ n)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    split_ifs with h
    · rw [show ((x : ℤ) - z).natAbs = (((n - 1 - x : ℕ) : ℤ) - (n - 1 - z : ℕ)).natAbs by omega]
    · rfl
  rw [hL, hR, sum_dist_split f hz] at hstep
  exact hstep

/-- **The column row sums at every width** (generic column value, jumps with `(R)`). -/
theorem row_colG (hS : 0 < S) (hc : RowChecks V) {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolG V S n x ≤ hBG V S * JbdE329 := by
  by_cases hn : n < 60
  · have hk := nat_le_real (hc.k1 n hn z hz)
    push_cast at hk
    have h1 : ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolG V S n x ≤
        (∑ x ∈ range n, (lkTE pkJQTE (x - z + (z - x)) : ℝ) * (hNatG V n x : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_range.1 hx
      rw [natAbs_sub_eq]
      have hj := JqE_le (x - z + (z - x)) (by omega)
      calc JqE (x - z + (z - x)) * hcolG V S n x ≤ (lkTE pkJQTE (x - z + (z - x)) : ℝ) / 1000000000000 *
            hcolG V S n x := mul_le_mul_of_nonneg_right hj (hcolG_nonneg V hS n x)
        _ = _ := by
            unfold hcolG
            field_simp
    have h3 := mul_le_mul_of_nonneg_left jbd_lowTE (hBG_nonneg V hS)
    have h4 : (∑ x ∈ range n, (lkTE pkJQTE (x - z + (z - x)) : ℝ) * (hNatG V n x : ℝ)) / (1000000000000 * S) ≤
        hBG V S * ((JLTE : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      unfold hBG
      calc _ ≤ ((hBNG V : ℝ) * (JLTE : ℝ)) / (1000000000000 * S) := div_le_div_of_nonneg_right hk hS'.le
        _ = _ := by
            field_simp
    linarith
  · have hs := wide_splitG V hS JqE JqE_nonneg (by omega : 60 ≤ n) hz
    have hsL := side_G V hS (dLNG V) hc.k2L hc.k3L z
    have hsR := side_G V hS (dRNG V) hc.k2R hc.k3R (n - 1 - z)
    rw [← jbd_eq_half]
    have e : hBG V S * (∑ u ∈ range (z + 1), JqE u + ∑ u ∈ range (n - 1 - z + 1), JqE u - JqE 0) =
        hBG V S * ∑ u ∈ range (z + 1), JqE u + hBG V S * ∑ u ∈ range (n - 1 - z + 1), JqE u - hBG V S * JqE 0 := by
      ring
    rw [e] at hs
    linarith

/-- **The column row sums at every width** (generic column value, exempt jumps). -/
theorem row_colFG (hS : 0 < S) (hc : RowChecksF V) {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolG V S n x ≤ hBG V S * JFbdE329 := by
  by_cases hn : n < 60
  · have hk := nat_le_real (hc.k1 n hn z hz)
    push_cast at hk
    have h1 : ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolG V S n x ≤
        (∑ x ∈ range n, (lkTE pkJFQTE (x - z + (z - x)) : ℝ) * (hNatG V n x : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_range.1 hx
      rw [natAbs_sub_eq]
      have hj := JfE_le (x - z + (z - x)) (by omega)
      calc JfE (x - z + (z - x)) * hcolG V S n x ≤ (lkTE pkJFQTE (x - z + (z - x)) : ℝ) / 1000000000000 *
            hcolG V S n x := mul_le_mul_of_nonneg_right hj (hcolG_nonneg V hS n x)
        _ = _ := by
            unfold hcolG
            field_simp
    have h3 := mul_le_mul_of_nonneg_left jfbd_lowTE (hBG_nonneg V hS)
    have h4 : (∑ x ∈ range n, (lkTE pkJFQTE (x - z + (z - x)) : ℝ) * (hNatG V n x : ℝ)) / (1000000000000 * S) ≤
        hBG V S * ((JFLTE : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      unfold hBG
      calc _ ≤ ((hBNG V : ℝ) * (JFLTE : ℝ)) / (1000000000000 * S) := div_le_div_of_nonneg_right hk hS'.le
        _ = _ := by
            field_simp
    linarith
  · have hs := wide_splitG V hS JfE JfE_nonneg (by omega : 60 ≤ n) hz
    have hsL := side_FG V hS (dLNG V) hc.k2L hc.k3L z
    have hsR := side_FG V hS (dRNG V) hc.k2R hc.k3R (n - 1 - z)
    rw [← jfbd_eq_half]
    have e : hBG V S * (∑ u ∈ range (z + 1), JfE u + ∑ u ∈ range (n - 1 - z + 1), JfE u - JfE 0) =
        hBG V S * ∑ u ∈ range (z + 1), JfE u + hBG V S * ∑ u ∈ range (n - 1 - z + 1), JfE u - hBG V S * JfE 0 := by
      ring
    rw [e] at hs
    linarith

/-- **Row sums of a jump then a column value** (jumps with `(R)`): at most `h_B · JbdE329`. -/
theorem rowsumG (hS : 0 < S) (hc : RowChecks V) (c : G.Block) (T : Finset G.Block)
    (hT : ∀ e ∈ T, 12 ≤ G.blockDist c e) :
    ∑ e ∈ T, jwE329 c e * hcolG V S G.nx e.1.val ≤ hBG V S * JbdE329 :=
  (landing_colTE c T hT (hcolG V S G.nx) (hcolG_nonneg V hS G.nx)).trans (row_colG V hS hc c.1.isLt)

/-- **Row sums of a jump then a column value** (exempt jumps): at most `h_B · JFbdE329`. -/
theorem rowsum_fullG (hS : 0 < S) (hc : RowChecksF V) (c : G.Block) (T : Finset G.Block) :
    ∑ e ∈ T, jwE329 c e * hcolG V S G.nx e.1.val ≤ hBG V S * JFbdE329 :=
  (landing_col_fullTE c T (hcolG V S G.nx) (hcolG_nonneg V hS G.nx)).trans (row_colFG V hS hc c.1.isLt)

end S3Geom

end QECML
