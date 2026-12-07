import QECML.TwoD.STRowChk
import QECML.TwoD.STSpec
import QECML.TwoD.T2ColRowG
import QECML.TwoD.T2FacT354

/-!
# Stacked T2*: row sums of a jump then a column value, every width

The transfer of the stacked chain in the order the chain composes it: from an exit block `c`, a jump to a landing block
`e` (`|e - c|∞ ≥ 12` for jumps with `(R)`, weight `jwT354 c e`), then a column value `ε(x) · V(class x) / S` of the
landing column (`hcolS V S`, the value class capped at `50`). Generated from
`T2ColRow.lean` and `T2ColRowG.lean` (landing at `q = qUpT354`, narrow codes `n < 100`, near-edge exits `d < 61`).

* `landing_colST`, `landing_col_fullST`: the landing weights summed over the rows of one landing column are at most
  `Jq(|x - z|)` (resp. `Jf`).
* `RowChecksS V`, `RowChecksFS V`: the kernel row checks of a column table (`STRowChk`).
* `rowsumS`, `rowsum_fullS`: over any finite set of landing blocks at block distance `≥ 12` from the exit (resp. any
  finite set), the jump weight times the column value sums to at most `h_B · JbdT354` (resp. `h_B · JFbdT354`),
  `h_B = ε_b V(50, 50) / S`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The landing total over all rows. -/
noncomputable def totS : ℝ := ((totQST : ℚ) : ℝ)

/-- The landing total over the rows with `|dy| ≥ 12`. -/
noncomputable def tYS : ℝ := ((tYQST : ℚ) : ℝ)

/-- The landing bound of one column at offset `u` (jumps with `|v|∞ ≥ 12`). -/
noncomputable def JqS (u : ℕ) : ℝ := (qUpT354 : ℝ) ^ u * (if 12 ≤ u then totS else tYS)

/-- The landing bound of one column at offset `u` (exempt jumps). -/
noncomputable def JfS (u : ℕ) : ℝ := (qUpT354 : ℝ) ^ u * totS

theorem totS_eq : totS = 1 / (1 - (qpUpT354 : ℝ)) + (qmUpT354 : ℝ) / (1 - (qmUpT354 : ℝ)) := by
  unfold totS totQST
  push_cast
  ring

theorem tYS_eq : tYS = (qpUpT354 : ℝ) ^ 12 / (1 - (qpUpT354 : ℝ)) + (qmUpT354 : ℝ) ^ 12 / (1 - (qmUpT354 : ℝ)) := by
  unfold tYS tYQST
  push_cast
  ring

theorem totS_nonneg : 0 ≤ totS := by
  unfold totS
  exact Rat.cast_nonneg.2 (by norm_num [totQST, qpUpT354, qmUpT354])

theorem tYS_nonneg : 0 ≤ tYS := by
  unfold tYS
  exact Rat.cast_nonneg.2 (by norm_num [tYQST, qpUpT354, qmUpT354])

theorem qS_nonneg : (0 : ℝ) ≤ (qUpT354 : ℝ) := rq_boundsT354.1

theorem qS_lt_one : (qUpT354 : ℝ) < 1 := rq_boundsT354.2.1

theorem JqS_nonneg (u : ℕ) : 0 ≤ JqS u := by
  unfold JqS
  split_ifs
  · exact mul_nonneg (pow_nonneg qS_nonneg _) totS_nonneg
  · exact mul_nonneg (pow_nonneg qS_nonneg _) tYS_nonneg

theorem JfS_nonneg (u : ℕ) : 0 ≤ JfS u := mul_nonneg (pow_nonneg qS_nonneg _) totS_nonneg

theorem JqS_le (u : ℕ) (hu : u < 100) : JqS u ≤ (STk.lk pkJQST u : ℝ) / 1000000000000 := by
  have h := (Rat.cast_le (K := ℝ)).2 (jq_le_ST u hu)
  unfold JqS totS tYS
  by_cases h12 : 12 ≤ u
  · rw [ite_eq_left h12] at h ⊢
    push_cast at h ⊢
    exact h
  · rw [ite_eq_right h12] at h ⊢
    push_cast at h ⊢
    exact h

theorem JfS_le (u : ℕ) (hu : u < 100) : JfS u ≤ (STk.lk pkJFQST u : ℝ) / 1000000000000 := by
  have h := (Rat.cast_le (K := ℝ)).2 (jf_le_ST u hu)
  unfold JfS totS
  push_cast at h ⊢
  exact h

/-- **Landing by columns** (jumps with `(R)`): the jump weights from `c` to a finite set of landing blocks at block
distance `≥ 12`, times a function of the landing column, sum to at most `Σ_x Jq(|x - c_x|) · H x`. -/
theorem landing_colST (c : G.Block) (S : Finset G.Block) (hS : ∀ e ∈ S, 12 ≤ G.blockDist c e) (H : ℕ → ℝ)
    (hH : ∀ x, 0 ≤ H x) :
    ∑ e ∈ S, jwT354 c e * H e.1.val ≤ ∑ x ∈ range G.nx, JqS ((x : ℤ) - c.1.val).natAbs * H x := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range G.nx) (g := fun e => e.1.val)
    (fun e _ => Finset.mem_range.2 e.1.isLt)]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfib : ∑ e ∈ S with e.1.val = x, jwT354 c e * H e.1.val =
      (∑ e ∈ S with e.1.val = x, jwT354 c e) * H x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hH x)
  have hw : ∀ e ∈ S.filter (fun e => e.1.val = x), jwT354 c e ≤
      (qUpT354 : ℝ) ^ ((x : ℤ) - c.1.val).natAbs * gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) ((e.2.val : ℤ) - c.2.val) := by
    intro e he
    have hx := (Finset.mem_filter.1 he).2
    rw [jw_eqT354]
    beta_reduce
    have := landing_weight_leT354 ((e.1.val : ℤ) - c.1.val) ((e.2.val : ℤ) - c.2.val)
    rw [hx] at this ⊢
    exact this
  refine (Finset.sum_le_sum hw).trans ?_
  rw [← Finset.mul_sum]
  unfold JqS
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  have hinj : Set.InjOn (fun e : G.Block => (e.2.val : ℤ) - c.2.val)
      ((S.filter (fun e => e.1.val = x) : Finset G.Block) : Set G.Block) := by
    intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    simp only at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← Finset.sum_image (f := fun y => gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) y) hinj]
  by_cases h12 : 12 ≤ ((x : ℤ) - c.1.val).natAbs
  · rw [ite_eq_left h12, totS_eq]
    exact sum_gy_le hp0 hp1 hm0 hm1 _
  · rw [ite_eq_right h12, tYS_eq]
    refine sum_gy_le_tail hp0 hp1 hm0 hm1 _ fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    have hx := (Finset.mem_filter.1 he).2
    have hd := hS e (Finset.mem_filter.1 he).1
    have e1 := ndist_eq_natAbs c.1.val e.1.val
    have e2 := ndist_eq_natAbs c.2.val e.2.val
    have hdd : G.blockDist c e = max (ndist c.1.val e.1.val) (ndist c.2.val e.2.val) := rfl
    omega

/-- **Landing by columns** (exempt jumps). -/
theorem landing_col_fullST (c : G.Block) (S : Finset G.Block) (H : ℕ → ℝ) (hH : ∀ x, 0 ≤ H x) :
    ∑ e ∈ S, jwT354 c e * H e.1.val ≤ ∑ x ∈ range G.nx, JfS ((x : ℤ) - c.1.val).natAbs * H x := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range G.nx) (g := fun e => e.1.val)
    (fun e _ => Finset.mem_range.2 e.1.isLt)]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfib : ∑ e ∈ S with e.1.val = x, jwT354 c e * H e.1.val =
      (∑ e ∈ S with e.1.val = x, jwT354 c e) * H x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hH x)
  have hw : ∀ e ∈ S.filter (fun e => e.1.val = x), jwT354 c e ≤
      (qUpT354 : ℝ) ^ ((x : ℤ) - c.1.val).natAbs * gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) ((e.2.val : ℤ) - c.2.val) := by
    intro e he
    have hx := (Finset.mem_filter.1 he).2
    rw [jw_eqT354]
    beta_reduce
    have := landing_weight_leT354 ((e.1.val : ℤ) - c.1.val) ((e.2.val : ℤ) - c.2.val)
    rw [hx] at this ⊢
    exact this
  refine (Finset.sum_le_sum hw).trans ?_
  rw [← Finset.mul_sum]
  unfold JfS
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  have hinj : Set.InjOn (fun e : G.Block => (e.2.val : ℤ) - c.2.val)
      ((S.filter (fun e => e.1.val = x) : Finset G.Block) : Set G.Block) := by
    intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    simp only at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← Finset.sum_image (f := fun y => gy (qpUpT354 : ℝ) (qmUpT354 : ℝ) y) hinj, totS_eq]
  exact sum_gy_le hp0 hp1 hm0 hm1 _

/-- The zone sums: the left zone, and the right zone read from the right side. -/
theorem sum_zoneL_ST (g : ℕ → ℝ) {n : ℕ} (hn : 50 ≤ n) :
    ∑ x ∈ range n, (if x < 50 then g x else 0) = ∑ a ∈ range 50, g a := by
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  rw [Finset.sum_eq_zero (s := Finset.Ico 50 n) fun x hx => ite_eq_right (by
    have := (Finset.mem_Ico.1 hx).1
    omega), add_zero]
  exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx)

theorem sum_zoneR_ST (g : ℕ → ℝ) {n : ℕ} (hn : 50 ≤ n) :
    ∑ x ∈ range n, (if n - 50 ≤ x then g (n - 1 - x) else 0) = ∑ b ∈ range 50, g b := by
  rw [← Finset.sum_range_reflect]
  have h : ∀ b ∈ range n, (if n - 50 ≤ n - 1 - b then g (n - 1 - (n - 1 - b)) else 0) =
      if b < 50 then g b else 0 := by
    intro b hb
    have := Finset.mem_range.1 hb
    by_cases h30 : b < 50
    · rw [ite_eq_left (by omega), ite_eq_left h30]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right h30]
  rw [Finset.sum_congr rfl h]
  exact sum_zoneL_ST g hn

/-- The half landing bound `Jhalf = Σ_{u ≥ 0} Jq(u)`. -/
noncomputable def JhalfS : ℝ :=
  (∑ k ∈ range 12, (qUpT354 : ℝ) ^ k) * tYS + (qUpT354 : ℝ) ^ 12 * totS / (1 - (qUpT354 : ℝ))

/-- The exempt half landing bound `Σ_{u ≥ 0} Jf(u)`. -/
noncomputable def JhalfFS : ℝ := totS / (1 - (qUpT354 : ℝ))

theorem half_eqS (d : ℕ) (hd : 11 ≤ d) :
    ∑ u ∈ range (d + 1), JqS u + (qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ)) = JhalfS := by
  have hq1 : (1 : ℝ) - qUpT354 ≠ 0 := by linarith [qS_lt_one]
  induction d, hd using Nat.le_induction with
  | base =>
    unfold JhalfS
    rw [Finset.sum_mul]
    have h : ∑ u ∈ range (11 + 1), JqS u = ∑ k ∈ range 12, (qUpT354 : ℝ) ^ k * tYS :=
      Finset.sum_congr rfl fun u hu => by
        unfold JqS
        rw [ite_eq_right (by have := Finset.mem_range.1 hu; omega)]
    rw [h]
  | succ d hd ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold JqS
    rw [ite_eq_left (by omega)]
    field_simp
    ring

theorem halfF_eqS (d : ℕ) :
    ∑ u ∈ range (d + 1), JfS u + (qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ)) = JhalfFS := by
  have hq1 : (1 : ℝ) - qUpT354 ≠ 0 := by linarith [qS_lt_one]
  induction d with
  | zero =>
    unfold JhalfFS JfS
    simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul]
    field_simp
    ring
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold JfS
    field_simp
    ring_nf

theorem jbd_eq_halfS : 2 * JhalfS - JqS 0 = JbdT354 := by
  unfold JhalfS JqS JbdT354
  rw [ite_eq_right (by norm_num), totS_eq, tYS_eq, box_sum_eq11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem jfbd_eq_halfS : 2 * JhalfFS - JfS 0 = JFbdT354 := by
  have hq1 : (1 : ℝ) - qUpT354 ≠ 0 := by linarith [qS_lt_one]
  unfold JhalfFS JfS JFbdT354
  rw [totS_eq]
  field_simp
  ring

theorem jhalf_lowST : (JHLST : ℝ) / 1000000000000 ≤ JhalfS := by
  have h := (Rat.cast_le (K := ℝ)).2 jhalf_lowQ_ST
  push_cast at h
  unfold JhalfS totS tYS
  exact h

theorem jhalff_lowST : (JHFLST : ℝ) / 1000000000000 ≤ JhalfFS := by
  have h := (Rat.cast_le (K := ℝ)).2 jhalff_lowQ_ST
  push_cast at h
  unfold JhalfFS totS
  exact h

theorem jbd_lowST : (JLST : ℝ) / 1000000000000 ≤ JbdT354 := by
  have h := (Rat.cast_le (K := ℝ)).2 jbd_lowQ_ST
  push_cast at h
  unfold JbdT354
  rw [← totS_eq, ← tYS_eq]
  unfold totS tYS
  exact h

theorem jfbd_lowST : (JFLST : ℝ) / 1000000000000 ≤ JFbdT354 := by
  have h := (Rat.cast_le (K := ℝ)).2 jfbd_lowQ_ST
  push_cast at h
  unfold JFbdT354
  rw [← totS_eq]
  unfold totS
  exact h

variable (V : ℕ → ℕ) {S : ℝ}

/-- The column value. -/
noncomputable def hcolS (V : ℕ → ℕ) (S : ℝ) (n x : ℕ) : ℝ := (hNatS V n x : ℝ) / S

/-- The bulk column value. -/
noncomputable def hBS (V : ℕ → ℕ) (S : ℝ) : ℝ := (hBNS V : ℝ) / S

/-- The kernel checks of a column table for jumps with `(R)`: every exit of every code with fewer than 100 columns
(`K1`), the near-edge inequality of each side at exit distances `d < 61` (`K2`), the tail bracket (`K3`). -/
structure RowChecksS (V : ℕ → ℕ) : Prop where
  k1 : ∀ n : ℕ, n < 100 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, STk.lk pkJQST (x - z + (z - x)) * hNatS V n x ≤ hBNS V * JLST
  k2L : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJQST u +
    ∑ a ∈ range 50, STk.lk pkJQST (a - d + (d - a)) * dLNS V a ≤ hBNS V * JHLST
  k2R : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJQST u +
    ∑ a ∈ range 50, STk.lk pkJQST (a - d + (d - a)) * dRNS V a ≤ hBNS V * JHLST
  k3L : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dLNS V a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354))
  k3R : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dRNS V a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354))

/-- The kernel checks of a column table for exempt jumps. -/
structure RowChecksFS (V : ℕ → ℕ) : Prop where
  k1 : ∀ n : ℕ, n < 100 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, STk.lk pkJFQST (x - z + (z - x)) * hNatS V n x ≤ hBNS V * JFLST
  k2L : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJFQST u +
    ∑ a ∈ range 50, STk.lk pkJFQST (a - d + (d - a)) * dLNS V a ≤ hBNS V * JHFLST
  k2R : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJFQST u +
    ∑ a ∈ range 50, STk.lk pkJFQST (a - d + (d - a)) * dRNS V a ≤ hBNS V * JHFLST
  k3L : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dLNS V a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354))
  k3R : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dRNS V a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354))

theorem hcolS_nonneg (hS : 0 < S) (n x : ℕ) : 0 ≤ hcolS V S n x := by
  unfold hcolS
  exact div_nonneg (Nat.cast_nonneg _) hS.le

theorem hBS_nonneg (hS : 0 < S) : 0 ≤ hBS V S := by
  unfold hBS
  exact div_nonneg (Nat.cast_nonneg _) hS.le

/-- In a code with at least 100 columns: the column value is the bulk value plus the excess of the side zone. -/
theorem hcol_wideS (hS : 0 < S) {n x : ℕ} (hn : 100 ≤ n) (hx : x < n) :
    hcolS V S n x ≤ hBS V S + (if x < 50 then (dLNS V x : ℝ) / S else 0) +
      (if n - 50 ≤ x then (dRNS V (n - 1 - x) : ℝ) / S else 0) := by
  unfold hcolS hBS
  by_cases hl : x < 50
  · rw [ite_eq_left hl, ite_eq_right (by omega), add_zero]
    have he : STk.epsN x (n - 1 - x) = STk.epsN x 50 := by
      rw [STk.epsN_eq, STk.epsN_eq]
      by_cases h3 : x < 3
      · rw [ite_eq_left (Or.inl h3), ite_eq_left (Or.inl h3)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hN : STk.vix x (n - 1 - x) = STk.vix x 50 := by
      rw [STk.vix_eq, STk.vix_eq]
      omega
    have hk : hNatS V n x ≤ hBNS V + dLNS V x := by
      unfold hNatS dLNS
      rw [he, hN]
      omega
    have hk' := nat_le_real hk
    push_cast at hk'
    rw [← add_div]
    exact div_le_div_of_nonneg_right hk' hS.le
  · rw [ite_eq_right hl, add_zero]
    by_cases hr : n - 50 ≤ x
    · rw [ite_eq_left hr]
      have he : STk.epsN x (n - 1 - x) = STk.epsN 50 (n - 1 - x) := by
        rw [STk.epsN_eq, STk.epsN_eq]
        by_cases h3 : n - 1 - x < 3
        · rw [ite_eq_left (Or.inr h3), ite_eq_left (Or.inr h3)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hN : STk.vix x (n - 1 - x) = STk.vix 50 (n - 1 - x) := by
        rw [STk.vix_eq, STk.vix_eq]
        omega
      have hk : hNatS V n x ≤ hBNS V + dRNS V (n - 1 - x) := by
        unfold hNatS dRNS
        rw [he, hN]
        omega
      have hk' := nat_le_real hk
      push_cast at hk'
      rw [← add_div]
      exact div_le_div_of_nonneg_right hk' hS.le
    · rw [ite_eq_right hr, add_zero]
      have hk : hNatS V n x = hBNS V := by
        unfold hNatS hBNS
        rw [STk.epsN_eq]
        rw [ite_eq_right (by omega), show STk.vix x (n - 1 - x) = STk.vix 50 50 by rw [STk.vix_eq, STk.vix_eq]; omega]
      rw [hk]

/-- **One side of a wide code** (generic column value, jumps with `(R)`). -/
theorem side_S (hS : 0 < S) (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJQST u +
      ∑ a ∈ range 50, STk.lk pkJQST (a - d + (d - a)) * dN a ≤ hBNS V * JHLST)
    (hK3 : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dN a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354)))
    (d : ℕ) :
    hBS V S * ∑ u ∈ range (d + 1), JqS u + ∑ a ∈ range 50, JqS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
      hBS V S * JhalfS := by
  have hB0 := hBS_nonneg V hS
  by_cases hd : d < 61
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JqS u ≤ (∑ u ∈ range (d + 1), (STk.lk pkJQST u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JqS_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 50, JqS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
        (∑ a ∈ range 50, (STk.lk pkJQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JqS_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hS.le
      calc JqS (a - d + (d - a)) * ((dN a : ℝ) / S)
          ≤ (STk.lk pkJQST (a - d + (d - a)) : ℝ) / 1000000000000 * ((dN a : ℝ) / S) :=
            mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by
            field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hB0
    have h5 := mul_le_mul_of_nonneg_left jhalf_lowST hB0
    have h6 : hBS V S * ((∑ u ∈ range (d + 1), (STk.lk pkJQST u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 50, (STk.lk pkJQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) ≤
        hBS V S * ((JHLST : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      have := div_le_div_of_nonneg_right hk hS'.le
      unfold hBS
      calc _ = ((hBNS V : ℝ) * ∑ u ∈ range (d + 1), (STk.lk pkJQST u : ℝ) +
            ∑ a ∈ range 50, (STk.lk pkJQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
            field_simp
        _ ≤ ((hBNS V : ℝ) * (JHLST : ℝ)) / (1000000000000 * S) := this
        _ = _ := by
            field_simp
    linarith
  · have hh := half_eqS d (by omega)
    have hEL : ∑ a ∈ range 50, JqS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) =
        (qUpT354 : ℝ) ^ (d - 49) * totS * ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * ((dN a : ℝ) / S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JqS
      rw [ite_eq_left (by omega), show ((a : ℤ) - d).natAbs = (d - 49) + (49 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hk' : ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * ((dN a : ℝ) / S) ≤
        hBS V S * ((qUpT354 : ℝ) ^ 50 / (1 - (qUpT354 : ℝ))) := by
      have := div_le_div_of_nonneg_right hk hS.le
      unfold hBS
      rw [Finset.sum_div] at this
      calc _ = ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * (dN a : ℝ) / S :=
            Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hpos : (0 : ℝ) ≤ (qUpT354 : ℝ) ^ (d - 49) * totS := mul_nonneg (pow_nonneg qS_nonneg _) totS_nonneg
    have hm := mul_le_mul_of_nonneg_left hk' hpos
    have hpow : (qUpT354 : ℝ) ^ (d - 49) * (qUpT354 : ℝ) ^ 50 = (qUpT354 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpT354 ≠ 0 := by linarith [qS_lt_one]
    have key : (qUpT354 : ℝ) ^ (d - 49) * totS * (hBS V S * ((qUpT354 : ℝ) ^ 50 / (1 - (qUpT354 : ℝ)))) =
        hBS V S * ((qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ))) := by
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JqS u = JhalfS - (qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-- **One side of a wide code** (generic column value, exempt jumps). -/
theorem side_FS (hS : 0 < S) (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 61 → hBNS V * ∑ u ∈ range (d + 1), STk.lk pkJFQST u +
      ∑ a ∈ range 50, STk.lk pkJFQST (a - d + (d - a)) * dN a ≤ hBNS V * JHFLST)
    (hK3 : ∑ a ∈ range 50, qUpT354 ^ (49 - a) * (dN a : ℚ) ≤ (hBNS V : ℚ) * (qUpT354 ^ 50 / (1 - qUpT354)))
    (d : ℕ) :
    hBS V S * ∑ u ∈ range (d + 1), JfS u + ∑ a ∈ range 50, JfS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
      hBS V S * JhalfFS := by
  have hB0 := hBS_nonneg V hS
  by_cases hd : d < 61
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JfS u ≤ (∑ u ∈ range (d + 1), (STk.lk pkJFQST u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JfS_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 50, JfS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) ≤
        (∑ a ∈ range 50, (STk.lk pkJFQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JfS_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / S := div_nonneg (Nat.cast_nonneg _) hS.le
      calc JfS (a - d + (d - a)) * ((dN a : ℝ) / S)
          ≤ (STk.lk pkJFQST (a - d + (d - a)) : ℝ) / 1000000000000 * ((dN a : ℝ) / S) :=
            mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by
            field_simp
    have h4 := mul_le_mul_of_nonneg_left h1 hB0
    have h5 := mul_le_mul_of_nonneg_left jhalff_lowST hB0
    have h6 : hBS V S * ((∑ u ∈ range (d + 1), (STk.lk pkJFQST u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 50, (STk.lk pkJFQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) ≤
        hBS V S * ((JHFLST : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      have := div_le_div_of_nonneg_right hk hS'.le
      unfold hBS
      calc _ = ((hBNS V : ℝ) * ∑ u ∈ range (d + 1), (STk.lk pkJFQST u : ℝ) +
            ∑ a ∈ range 50, (STk.lk pkJFQST (a - d + (d - a)) : ℝ) * (dN a : ℝ)) / (1000000000000 * S) := by
            field_simp
        _ ≤ ((hBNS V : ℝ) * (JHFLST : ℝ)) / (1000000000000 * S) := this
        _ = _ := by
            field_simp
    linarith
  · have hh := halfF_eqS d
    have hEL : ∑ a ∈ range 50, JfS ((a : ℤ) - d).natAbs * ((dN a : ℝ) / S) =
        (qUpT354 : ℝ) ^ (d - 49) * totS * ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * ((dN a : ℝ) / S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JfS
      rw [show ((a : ℤ) - d).natAbs = (d - 49) + (49 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hk' : ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * ((dN a : ℝ) / S) ≤
        hBS V S * ((qUpT354 : ℝ) ^ 50 / (1 - (qUpT354 : ℝ))) := by
      have := div_le_div_of_nonneg_right hk hS.le
      unfold hBS
      rw [Finset.sum_div] at this
      calc _ = ∑ a ∈ range 50, (qUpT354 : ℝ) ^ (49 - a) * (dN a : ℝ) / S :=
            Finset.sum_congr rfl fun a _ => by ring
        _ ≤ _ := this
        _ = _ := by ring
    have hpos : (0 : ℝ) ≤ (qUpT354 : ℝ) ^ (d - 49) * totS := mul_nonneg (pow_nonneg qS_nonneg _) totS_nonneg
    have hm := mul_le_mul_of_nonneg_left hk' hpos
    have hpow : (qUpT354 : ℝ) ^ (d - 49) * (qUpT354 : ℝ) ^ 50 = (qUpT354 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpT354 ≠ 0 := by linarith [qS_lt_one]
    have key : (qUpT354 : ℝ) ^ (d - 49) * totS * (hBS V S * ((qUpT354 : ℝ) ^ 50 / (1 - (qUpT354 : ℝ)))) =
        hBS V S * ((qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ))) := by
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JfS u = JhalfFS - (qUpT354 : ℝ) ^ (d + 1) * totS / (1 - (qUpT354 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-- The column sum of a wide code against its side zones (generic column value). -/
theorem wide_splitS (hS : 0 < S) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {n z : ℕ} (hn : 100 ≤ n) (hz : z < n) :
    ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolS V S n x ≤
      hBS V S * (∑ u ∈ range (z + 1), f u + ∑ u ∈ range (n - 1 - z + 1), f u - f 0) +
      ∑ a ∈ range 50, f ((a : ℤ) - z).natAbs * ((dLNS V a : ℝ) / S) +
      ∑ b ∈ range 50, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNS V b : ℝ) / S) := by
  have hstep : ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolS V S n x ≤
      hBS V S * ∑ x ∈ range n, f ((x : ℤ) - z).natAbs +
      ∑ x ∈ range n, (if x < 50 then f ((x : ℤ) - z).natAbs * ((dLNS V x : ℝ) / S) else 0) +
      ∑ x ∈ range n, (if n - 50 ≤ x then f ((x : ℤ) - z).natAbs * ((dRNS V (n - 1 - x) : ℝ) / S) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hcol_wideS V hS hn (Finset.mem_range.1 hx)) (hf ((x : ℤ) - z).natAbs)
    refine h.trans (le_of_eq ?_)
    split_ifs <;> ring
  have hL := sum_zoneL_ST (fun a => f ((a : ℤ) - z).natAbs * ((dLNS V a : ℝ) / S)) (by omega : 50 ≤ n)
  have hR : ∑ x ∈ range n, (if n - 50 ≤ x then f ((x : ℤ) - z).natAbs * ((dRNS V (n - 1 - x) : ℝ) / S) else 0) =
      ∑ b ∈ range 50, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNS V b : ℝ) / S) := by
    rw [← sum_zoneR_ST (fun b => f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs * ((dRNS V b : ℝ) / S)) (by omega : 50 ≤ n)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    split_ifs with h
    · rw [show ((x : ℤ) - z).natAbs = (((n - 1 - x : ℕ) : ℤ) - (n - 1 - z : ℕ)).natAbs by omega]
    · rfl
  rw [hL, hR, sum_dist_split f hz] at hstep
  exact hstep

/-- **The column row sums at every width** (generic column value, jumps with `(R)`). -/
theorem row_colS (hS : 0 < S) (hc : RowChecksS V) {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JqS ((x : ℤ) - z).natAbs * hcolS V S n x ≤ hBS V S * JbdT354 := by
  by_cases hn : n < 100
  · have hk := nat_le_real (hc.k1 n hn z hz)
    push_cast at hk
    have h1 : ∑ x ∈ range n, JqS ((x : ℤ) - z).natAbs * hcolS V S n x ≤
        (∑ x ∈ range n, (STk.lk pkJQST (x - z + (z - x)) : ℝ) * (hNatS V n x : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_range.1 hx
      rw [natAbs_sub_eq]
      have hj := JqS_le (x - z + (z - x)) (by omega)
      calc JqS (x - z + (z - x)) * hcolS V S n x ≤ (STk.lk pkJQST (x - z + (z - x)) : ℝ) / 1000000000000 *
            hcolS V S n x := mul_le_mul_of_nonneg_right hj (hcolS_nonneg V hS n x)
        _ = _ := by
            unfold hcolS
            field_simp
    have h3 := mul_le_mul_of_nonneg_left jbd_lowST (hBS_nonneg V hS)
    have h4 : (∑ x ∈ range n, (STk.lk pkJQST (x - z + (z - x)) : ℝ) * (hNatS V n x : ℝ)) / (1000000000000 * S) ≤
        hBS V S * ((JLST : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      unfold hBS
      calc _ ≤ ((hBNS V : ℝ) * (JLST : ℝ)) / (1000000000000 * S) := div_le_div_of_nonneg_right hk hS'.le
        _ = _ := by
            field_simp
    linarith
  · have hs := wide_splitS V hS JqS JqS_nonneg (by omega : 100 ≤ n) hz
    have hsL := side_S V hS (dLNS V) hc.k2L hc.k3L z
    have hsR := side_S V hS (dRNS V) hc.k2R hc.k3R (n - 1 - z)
    rw [← jbd_eq_halfS]
    have e : hBS V S * (∑ u ∈ range (z + 1), JqS u + ∑ u ∈ range (n - 1 - z + 1), JqS u - JqS 0) =
        hBS V S * ∑ u ∈ range (z + 1), JqS u + hBS V S * ∑ u ∈ range (n - 1 - z + 1), JqS u - hBS V S * JqS 0 := by
      ring
    rw [e] at hs
    linarith

/-- **The column row sums at every width** (generic column value, exempt jumps). -/
theorem row_colFS (hS : 0 < S) (hc : RowChecksFS V) {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JfS ((x : ℤ) - z).natAbs * hcolS V S n x ≤ hBS V S * JFbdT354 := by
  by_cases hn : n < 100
  · have hk := nat_le_real (hc.k1 n hn z hz)
    push_cast at hk
    have h1 : ∑ x ∈ range n, JfS ((x : ℤ) - z).natAbs * hcolS V S n x ≤
        (∑ x ∈ range n, (STk.lk pkJFQST (x - z + (z - x)) : ℝ) * (hNatS V n x : ℝ)) / (1000000000000 * S) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Finset.mem_range.1 hx
      rw [natAbs_sub_eq]
      have hj := JfS_le (x - z + (z - x)) (by omega)
      calc JfS (x - z + (z - x)) * hcolS V S n x ≤ (STk.lk pkJFQST (x - z + (z - x)) : ℝ) / 1000000000000 *
            hcolS V S n x := mul_le_mul_of_nonneg_right hj (hcolS_nonneg V hS n x)
        _ = _ := by
            unfold hcolS
            field_simp
    have h3 := mul_le_mul_of_nonneg_left jfbd_lowST (hBS_nonneg V hS)
    have h4 : (∑ x ∈ range n, (STk.lk pkJFQST (x - z + (z - x)) : ℝ) * (hNatS V n x : ℝ)) / (1000000000000 * S) ≤
        hBS V S * ((JFLST : ℝ) / 1000000000000) := by
      have hS' : (0 : ℝ) < 1000000000000 * S := by positivity
      unfold hBS
      calc _ ≤ ((hBNS V : ℝ) * (JFLST : ℝ)) / (1000000000000 * S) := div_le_div_of_nonneg_right hk hS'.le
        _ = _ := by
            field_simp
    linarith
  · have hs := wide_splitS V hS JfS JfS_nonneg (by omega : 100 ≤ n) hz
    have hsL := side_FS V hS (dLNS V) hc.k2L hc.k3L z
    have hsR := side_FS V hS (dRNS V) hc.k2R hc.k3R (n - 1 - z)
    rw [← jfbd_eq_halfS]
    have e : hBS V S * (∑ u ∈ range (z + 1), JfS u + ∑ u ∈ range (n - 1 - z + 1), JfS u - JfS 0) =
        hBS V S * ∑ u ∈ range (z + 1), JfS u + hBS V S * ∑ u ∈ range (n - 1 - z + 1), JfS u - hBS V S * JfS 0 := by
      ring
    rw [e] at hs
    linarith

/-- **Row sums of a jump then a column value** (jumps with `(R)`): at most `h_B · JbdT354`. -/
theorem rowsumS (hS : 0 < S) (hc : RowChecksS V) (c : G.Block) (T : Finset G.Block)
    (hT : ∀ e ∈ T, 12 ≤ G.blockDist c e) :
    ∑ e ∈ T, jwT354 c e * hcolS V S G.nx e.1.val ≤ hBS V S * JbdT354 :=
  (landing_colST c T hT (hcolS V S G.nx) (hcolS_nonneg V hS G.nx)).trans (row_colS V hS hc c.1.isLt)

/-- **Row sums of a jump then a column value** (exempt jumps): at most `h_B · JFbdT354`. -/
theorem rowsum_fullS (hS : 0 < S) (hc : RowChecksFS V) (c : G.Block) (T : Finset G.Block) :
    ∑ e ∈ T, jwT354 c e * hcolS V S G.nx e.1.val ≤ hBS V S * JFbdT354 :=
  (landing_col_fullST c T (hcolS V S G.nx) (hcolS_nonneg V hS G.nx)).trans (row_colFS V hS hc c.1.isLt)

end S3Geom

end QECML
