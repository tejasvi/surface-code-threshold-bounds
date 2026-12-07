import QECML.TwoD.STBridge

/-!
# Stacked T2*: untracked one-move column sums

A real one-move sum over the column offsets `|dx| ≤ A` from column `x` with levels `epsC` and values at the value
classes is at most the kernel's `sumC` at the class `(min x C, min (n - 1 - x) C)` for any cap `C ≥ 50 + A`
(`bridgeST`); with the column coefficients of `offBox 6 10` and `offBox 6 21` (counts `n0Pk`, `n1Pk` and tilted sums
`t0Pk`, `t1Pk`, checked by the kernel) this bounds the untilted sums (`red_N0_ST`, `red_N1_ST`, `red_L0_ST`, at the
check class, cap `71`, and `red_L0s_ST` at the step class, cap `60`) and the per-block T2 sums of steps and links
(`red_T0_ST`, `red_T1_ST`).
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- **The column bridge** at a cap `C ≥ 50 + A`. -/
theorem bridgeST {A C : ℕ} (hAC : 50 + A ≤ C) (cf : ℕ) {c : ℤ → ℝ} {Qc : ℝ} (hQ : 0 < Qc)
    (hc : ∀ j < 2 * A + 1, c ((j : ℤ) - A) ≤ (STk.lk cf j : ℝ) / Qc) (v : ℕ → ℕ) {n x : ℕ} (hx : x < n) :
    ∑ dx ∈ Icc (-(A : ℤ)) A, (if 0 ≤ (x : ℤ) + dx ∧ (x : ℤ) + dx < n then
      c dx * (epsC n (869/181) 3.62e-4 ((x : ℤ) + dx) *
        (v (STk.vix ((x : ℤ) + dx).toNat (n - 1 - ((x : ℤ) + dx).toNat)) : ℝ)) else 0) ≤
    (STk.sumC A cf v (min x C) (min (n - 1 - x) C) : ℝ) / (Qc * 1000000) := by
  have hQ' : 0 < Qc * 1000000 := mul_pos hQ (by norm_num)
  rw [STk.sumC_eq, Nat.cast_sum, Finset.sum_div]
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
    have hcond : A ≤ min x C + j ∧ j ≤ min (n - 1 - x) C + A := by omega
    rw [ite_eq_left hcond, epsC_eq_ST hin.1 hin.2]
    have ht : (((x : ℤ) + ((j : ℤ) - A)).toNat : ℤ) = (x : ℤ) + ((j : ℤ) - A) := Int.toNat_of_nonneg hin.1
    generalize ((x : ℤ) + ((j : ℤ) - A)).toNat = t at ht ⊢
    have hE : STk.epsN t (n - 1 - t) = STk.epsN (min x C + j - A) (min (n - 1 - x) C + A - j) := by
      rw [STk.epsN_eq, STk.epsN_eq]
      by_cases h1 : t < 3 ∨ n - 1 - t < 3
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have hN : STk.vix t (n - 1 - t) = STk.vix (min x C + j - A) (min (n - 1 - x) C + A - j) := by
      rw [STk.vix_eq, STk.vix_eq]
      omega
    rw [hE, hN]
    have he0 : (0 : ℝ) ≤ (STk.epsN (min x C + j - A) (min (n - 1 - x) C + A - j) : ℝ) / 1000000 *
        (v (STk.vix (min x C + j - A) (min (n - 1 - x) C + A - j)) : ℝ) := by positivity
    calc c ((j : ℤ) - A) * ((STk.epsN (min x C + j - A) (min (n - 1 - x) C + A - j) : ℝ) / 1000000 *
          (v (STk.vix (min x C + j - A) (min (n - 1 - x) C + A - j)) : ℝ))
        ≤ (STk.lk cf j : ℝ) / Qc * ((STk.epsN (min x C + j - A) (min (n - 1 - x) C + A - j) : ℝ) / 1000000 *
          (v (STk.vix (min x C + j - A) (min (n - 1 - x) C + A - j)) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hc j hj') he0
      _ = ((STk.lk cf j * STk.epsN (min x C + j - A) (min (n - 1 - x) C + A - j) *
            v (STk.vix (min x C + j - A) (min (n - 1 - x) C + A - j)) : ℕ) : ℝ) / (Qc * 1000000) := by
          push_cast
          field_simp
  · rw [ite_eq_right hin]
    exact div_nonneg (Nat.cast_nonneg _) hQ'.le

theorem wbdT_nonneg (v : ℤ × ℤ) : (0 : ℝ) ≤ ((WbdT354 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) :=
  Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpT354]) _) (by
    unfold HbdT354
    split_ifs
    · exact pow_nonneg (by norm_num [sUpT354]) _
    · exact pow_nonneg (by norm_num [sInvT354]) _))

/-- **Untilted column reduction** at a cap `C ≥ 50 + A`. -/
theorem colred_N_ST {A C : ℕ} (hAC : 50 + A ≤ C) (cfN : ℕ)
    (hcf : ∀ j : ℕ, j < 2 * A + 1 → ((offBox 6 A).filter (fun v => v.1 = (j : ℤ) - A)).card = STk.lk cfN j)
    (v : ℕ → ℕ) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A),
      epsB G (869/181) 3.62e-4 b * (v (vixB G b) : ℝ) ≤
    (STk.sumC A cfN v (min cur.1.val C) (min (G.nx - 1 - cur.1.val) C) : ℝ) / 1000000 := by
  have h := sum_offsets_col (G := G) 6 A (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun z => epsC G.nx (869/181) 3.62e-4 z * (v (STk.vix z.toNat (G.nx - 1 - z.toNat)) : ℝ))
    (fun z => mul_nonneg (epsC_nonneg (by norm_num) (by norm_num) z) (Nat.cast_nonneg _)) cur
  have hb := bridgeST hAC cfN (c := colSum 6 A (fun _ => (1 : ℝ))) (Qc := 1) one_pos (fun j hj => by
      rw [div_one]
      unfold colSum
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcf j hj]) v cur.1.isLt
  refine le_trans (le_of_eq ?_) (h.trans (hb.trans (le_of_eq (by ring))))
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Int.toNat_natCast, one_mul]
  rfl

/-- **Tilted column reduction** at a cap `C ≥ 50 + A`: for weights `g b ≤ εf(b) · Wbd(b - cur)`. -/
theorem colred_T_ST {A C : ℕ} (hAC : 50 + A ≤ C) (cfT : ℕ)
    (hcf : ∀ j : ℕ, j < 2 * A + 1 → ∑ v ∈ (offBox 6 A).filter (fun v => v.1 = (j : ℤ) - A),
      WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤ (STk.lk cfT j : ℚ) / 1000000000000)
    (cur : G.Block) (g : G.Block → ℝ)
    (hg : ∀ b, g b ≤ epsB G (869/181) 3.62e-4 b *
      ((WbdT354 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ))
    (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), g b * (v (vixB G b) : ℝ) ≤
    (STk.sumC A cfT v (min cur.1.val C) (min (G.nx - 1 - cur.1.val) C) : ℝ) / (1000000000000 * 1000000) := by
  have h := sum_offsets_col (G := G) 6 A (fun v => ((WbdT354 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ)) wbdT_nonneg
    (fun z => epsC G.nx (869/181) 3.62e-4 z * (v (STk.vix z.toNat (G.nx - 1 - z.toNat)) : ℝ))
    (fun z => mul_nonneg (epsC_nonneg (by norm_num) (by norm_num) z) (Nat.cast_nonneg _)) cur
  have hb := bridgeST hAC cfT (c := colSum 6 A (fun v => ((WbdT354 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ)))
    (Qc := 1000000000000) (by norm_num) (fun j hj => by
      have hcast := Rat.cast_le (K := ℝ).2 (hcf j hj)
      push_cast at hcast
      unfold colSum
      exact hcast) v cur.1.isLt
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (h.trans hb)
  have hv : (0 : ℝ) ≤ (v (vixB G b) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (hg b) hv
  simp only [Int.toNat_natCast]
  calc g b * (v (vixB G b) : ℝ)
      ≤ epsB G (869/181) 3.62e-4 b * ((WbdT354 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) *
          (v (vixB G b) : ℝ) := this
    _ = _ := by
        unfold epsB vixB
        ring

/-- The per-block T2 weights of a step and of a link are at most the level times the rational tilt bound. -/
theorem t2gG_step_leT_ST (cur b : G.Block) :
    t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) ≤ epsB G (869/181) 3.62e-4 b *
      ((WbdT354 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (t2g_step_leT354 cur b) (epsB_ST_nonneg b)

theorem t2gG_link_leT_ST (cur b : G.Block) :
    t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) ≤ epsB G (869/181) 3.62e-4 b *
      ((WbdT354 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (t2g_step_leT354 cur b) (epsB_ST_nonneg b)

/-! ### The column coefficients (kernel) -/

theorem cfN0_ST : ∀ j : ℕ, j < 21 → ((offBox 6 10).filter (fun v => v.1 = (j : ℤ) - 10)).card = STk.lk STk.n0Pk j := by
  decide +kernel

theorem cfN1_ST : ∀ j : ℕ, j < 43 → ((offBox 6 21).filter (fun v => v.1 = (j : ℤ) - 21)).card = STk.lk STk.n1Pk j := by
  decide +kernel

theorem cfT0_ST : ∀ j : ℕ, j < 21 → ∑ v ∈ (offBox 6 10).filter (fun v => v.1 = (j : ℤ) - 10),
    WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤ (STk.lk STk.t0Pk j : ℚ) / 1000000000000 := by
  decide +kernel

theorem cfT1_ST : ∀ j : ℕ, j < 43 → ∑ v ∈ (offBox 6 21).filter (fun v => v.1 = (j : ℤ) - 21),
    WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤ (STk.lk STk.t1Pk j : ℚ) / 1000000000000 := by
  decide +kernel

/-! ### The reductions used by the family bound -/

theorem red_N0_ST (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      epsB G (869/181) 3.62e-4 b * (v (vixB G b) : ℝ) ≤
    (STk.sumC 10 STk.n0Pk v (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 :=
  colred_N_ST (A := 10) (by norm_num) STk.n0Pk cfN0_ST v cur

theorem red_N1_ST (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      epsB G (869/181) 3.62e-4 b * (v (vixB G b) : ℝ) ≤
    (STk.sumC 21 STk.n1Pk v (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 :=
  colred_N_ST (A := 21) (by norm_num) STk.n1Pk cfN1_ST v cur

theorem red_L0_ST (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b ≤
    (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 := by
  have h := red_N0_ST cur (fun _ => 1)
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem red_L0s_ST (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b ≤
    (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) : ℝ) / 1000000 := by
  have h := colred_N_ST (A := 10) (C := 60) (by norm_num) STk.n0Pk cfN0_ST (fun _ => 1) cur
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem red_T0_ST (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * (v (vixB G b) : ℝ) ≤
    (STk.sumC 10 STk.t0Pk v (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / (1000000000000 * 1000000) :=
  colred_T_ST (A := 10) (by norm_num) STk.t0Pk cfT0_ST cur _ (t2gG_step_leT_ST cur) v

theorem red_T1_ST (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * (v (vixB G b) : ℝ) ≤
    (STk.sumC 21 STk.t1Pk v (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / (1000000000000 * 1000000) :=
  colred_T_ST (A := 21) (by norm_num) STk.t1Pk cfT1_ST cur _ (t2gG_link_leT_ST cur) v

end S3Geom

end QECML
