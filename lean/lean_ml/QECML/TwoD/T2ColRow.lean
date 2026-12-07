import QECML.TwoD.T2ColFam
import QECML.TwoD.T2ColRowChk
import QECML.TwoD.T2FinalE329

/-!
# Type-dependent levels: the row sums at `κ = 3`, every width

The transfer of the type-dependent T2 chain in the order the chain composes it, `K' = J F`: from an exit block `c`,
a jump to a landing root `e` (`|e - c|∞ ≥ 12`, weight `jwE329 c e`), then the family from `e` with the root's own level
(`epsB G 3 3.29e-4 e · FcTE G e`). Its row sums are at most the bulk value `h_B · JbdE329` at every exit block of every
code (`rowsum_TE`; `rowsum_fullTE` for exempt jumps against `JFbdE329`), so with `e^{λ off}` they are at most
`r = 0.77 ≤ 0.9` (`r_TE`; exempt `r1_TE`).

* `landing_colTE`, `landing_col_fullTE`: the landing weights summed over the rows of one landing column are at most
  `Jq(|x - z|)` (resp. `Jf`).
* `row_narrowTE`: codes with fewer than 60 columns, by the kernel checks `rowK1_TE`.
* `row_wideTE`: wider codes; the columns at distance `≥ 30` from both sides have the bulk value, and the excess of the
  30 columns at each side is paid by the landing mass that the side cuts off (`rowK2L_TE`, ..., `rowK3R_TE`).
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-! ### Landing bounds per column -/

/-- The landing total over all rows. -/
noncomputable def totE : ℝ := ((totQTE : ℚ) : ℝ)

/-- The landing total over the rows with `|dy| ≥ 12`. -/
noncomputable def tYE : ℝ := ((tYQTE : ℚ) : ℝ)

/-- The landing bound of one column at offset `u` (jumps with `|v|∞ ≥ 12`). -/
noncomputable def JqE (u : ℕ) : ℝ := (qUpE329 : ℝ) ^ u * (if 12 ≤ u then totE else tYE)

/-- The landing bound of one column at offset `u` (exempt jumps). -/
noncomputable def JfE (u : ℕ) : ℝ := (qUpE329 : ℝ) ^ u * totE

theorem totE_eq : totE = 1 / (1 - (qpUpE329 : ℝ)) + (qmUpE329 : ℝ) / (1 - (qmUpE329 : ℝ)) := by
  unfold totE totQTE
  push_cast
  ring

theorem tYE_eq : tYE = (qpUpE329 : ℝ) ^ 12 / (1 - (qpUpE329 : ℝ)) + (qmUpE329 : ℝ) ^ 12 / (1 - (qmUpE329 : ℝ)) := by
  unfold tYE tYQTE
  push_cast
  ring

theorem totE_nonneg : 0 ≤ totE := by
  unfold totE
  exact Rat.cast_nonneg.2 (by norm_num [totQTE, qpUpE329, qmUpE329])

theorem tYE_nonneg : 0 ≤ tYE := by
  unfold tYE
  exact Rat.cast_nonneg.2 (by norm_num [tYQTE, qpUpE329, qmUpE329])

theorem qE_nonneg : (0 : ℝ) ≤ (qUpE329 : ℝ) := rq_boundsE329.1

theorem qE_lt_one : (qUpE329 : ℝ) < 1 := rq_boundsE329.2.1

theorem JqE_nonneg (u : ℕ) : 0 ≤ JqE u := by
  unfold JqE
  split_ifs
  · exact mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg
  · exact mul_nonneg (pow_nonneg qE_nonneg _) tYE_nonneg

theorem JfE_nonneg (u : ℕ) : 0 ≤ JfE u := mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg

theorem JqE_le (u : ℕ) (hu : u < 70) : JqE u ≤ (lkTE pkJQTE u : ℝ) / 1000000000000 := by
  have h := (Rat.cast_le (K := ℝ)).2 (jq_le_TE u hu)
  unfold JqE totE tYE
  by_cases h12 : 12 ≤ u
  · rw [ite_eq_left h12] at h ⊢
    push_cast at h ⊢
    exact h
  · rw [ite_eq_right h12] at h ⊢
    push_cast at h ⊢
    exact h

theorem JfE_le (u : ℕ) (hu : u < 70) : JfE u ≤ (lkTE pkJFQTE u : ℝ) / 1000000000000 := by
  have h := (Rat.cast_le (K := ℝ)).2 (jf_le_TE u hu)
  unfold JfE totE
  push_cast at h ⊢
  exact h

/-- **Landing by columns** (jumps with `(R)`): the jump weights from `c` to a finite set of landing blocks at block
distance `≥ 12`, times a function of the landing column, sum to at most `Σ_x Jq(|x - c_x|) · H x`. -/
theorem landing_colTE (c : G.Block) (S : Finset G.Block) (hS : ∀ e ∈ S, 12 ≤ G.blockDist c e) (H : ℕ → ℝ)
    (hH : ∀ x, 0 ≤ H x) :
    ∑ e ∈ S, jwE329 c e * H e.1.val ≤ ∑ x ∈ range G.nx, JqE ((x : ℤ) - c.1.val).natAbs * H x := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsE329
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range G.nx) (g := fun e => e.1.val)
    (fun e _ => Finset.mem_range.2 e.1.isLt)]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfib : ∑ e ∈ S with e.1.val = x, jwE329 c e * H e.1.val =
      (∑ e ∈ S with e.1.val = x, jwE329 c e) * H x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hH x)
  have hw : ∀ e ∈ S.filter (fun e => e.1.val = x), jwE329 c e ≤
      (qUpE329 : ℝ) ^ ((x : ℤ) - c.1.val).natAbs * gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) ((e.2.val : ℤ) - c.2.val) := by
    intro e he
    have hx := (Finset.mem_filter.1 he).2
    rw [jw_eqE329]
    beta_reduce
    have := landing_weight_leE329 ((e.1.val : ℤ) - c.1.val) ((e.2.val : ℤ) - c.2.val)
    rw [hx] at this ⊢
    exact this
  refine (Finset.sum_le_sum hw).trans ?_
  rw [← Finset.mul_sum]
  unfold JqE
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  have hinj : Set.InjOn (fun e : G.Block => (e.2.val : ℤ) - c.2.val)
      ((S.filter (fun e => e.1.val = x) : Finset G.Block) : Set G.Block) := by
    intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    simp only at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← Finset.sum_image (f := fun y => gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) y) hinj]
  by_cases h12 : 12 ≤ ((x : ℤ) - c.1.val).natAbs
  · rw [ite_eq_left h12, totE_eq]
    exact sum_gy_le hp0 hp1 hm0 hm1 _
  · rw [ite_eq_right h12, tYE_eq]
    refine sum_gy_le_tail hp0 hp1 hm0 hm1 _ fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hy
    have hx := (Finset.mem_filter.1 he).2
    have hd := hS e (Finset.mem_filter.1 he).1
    have e1 := ndist_eq_natAbs c.1.val e.1.val
    have e2 := ndist_eq_natAbs c.2.val e.2.val
    have hdd : G.blockDist c e = max (ndist c.1.val e.1.val) (ndist c.2.val e.2.val) := rfl
    omega

/-- **Landing by columns** (exempt jumps). -/
theorem landing_col_fullTE (c : G.Block) (S : Finset G.Block) (H : ℕ → ℝ) (hH : ∀ x, 0 ≤ H x) :
    ∑ e ∈ S, jwE329 c e * H e.1.val ≤ ∑ x ∈ range G.nx, JfE ((x : ℤ) - c.1.val).natAbs * H x := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsE329
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := range G.nx) (g := fun e => e.1.val)
    (fun e _ => Finset.mem_range.2 e.1.isLt)]
  refine Finset.sum_le_sum fun x _ => ?_
  have hfib : ∑ e ∈ S with e.1.val = x, jwE329 c e * H e.1.val =
      (∑ e ∈ S with e.1.val = x, jwE329 c e) * H x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [(Finset.mem_filter.1 he).2]
  rw [hfib]
  refine mul_le_mul_of_nonneg_right ?_ (hH x)
  have hw : ∀ e ∈ S.filter (fun e => e.1.val = x), jwE329 c e ≤
      (qUpE329 : ℝ) ^ ((x : ℤ) - c.1.val).natAbs * gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) ((e.2.val : ℤ) - c.2.val) := by
    intro e he
    have hx := (Finset.mem_filter.1 he).2
    rw [jw_eqE329]
    beta_reduce
    have := landing_weight_leE329 ((e.1.val : ℤ) - c.1.val) ((e.2.val : ℤ) - c.2.val)
    rw [hx] at this ⊢
    exact this
  refine (Finset.sum_le_sum hw).trans ?_
  rw [← Finset.mul_sum]
  unfold JfE
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 _)
  have hinj : Set.InjOn (fun e : G.Block => (e.2.val : ℤ) - c.2.val)
      ((S.filter (fun e => e.1.val = x) : Finset G.Block) : Set G.Block) := by
    intro e he e' he' h
    rw [Finset.mem_coe, Finset.mem_filter] at he he'
    simp only at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← Finset.sum_image (f := fun y => gy (qpUpE329 : ℝ) (qmUpE329 : ℝ) y) hinj, totE_eq]
  exact sum_gy_le hp0 hp1 hm0 hm1 _

/-! ### Column values -/

/-- The value `ε(x) · F(class x)` of landing column `x` of a code with `n` columns. -/
noncomputable def hcolTE (n x : ℕ) : ℝ := (hNatTE n x : ℝ) / 1000000000000000000000000000000000000

/-- The bulk column value `h_B = ε_b · F(30, 30)`. -/
noncomputable def hBTE : ℝ := (hBNTE : ℝ) / 1000000000000000000000000000000000000

theorem hcolTE_nonneg (n x : ℕ) : 0 ≤ hcolTE n x := by
  unfold hcolTE
  positivity

/-- The root's level times its family factor is the column value of its column. -/
theorem epsFc_eq (e : G.Block) : epsB G 3 3.29e-4 e * FcTE G e = hcolTE G.nx e.1.val := by
  have h0 : (0 : ℤ) ≤ (e.1.val : ℤ) := Int.natCast_nonneg _
  have h1 : (e.1.val : ℤ) < G.nx := by exact_mod_cast e.1.isLt
  unfold FcTE hcolTE hNatTE
  rw [succ_valTE, epsB, epsC_eq_epsTE h0 h1, Int.toNat_natCast]
  have hr : lkTE tabW2TE (clsTE G.nx e.1.val) * lkTE tabPBTE (clsTE G.nx e.1.val) +
      1000000000000000 * lkTE tabRBTE (clsTE G.nx e.1.val) = rB2TE (nixTE e.1.val (G.nx - 1 - e.1.val)) := rfl
  rw [hr]
  push_cast
  ring

/-- In a code with at least 60 columns: the column value is the bulk value plus the excess of the side zone. -/
theorem hcol_wide {n x : ℕ} (hn : 60 ≤ n) (hx : x < n) :
    hcolTE n x ≤ hBTE + (if x < 30 then (dLNTE x : ℝ) / 1000000000000000000000000000000000000 else 0) +
      (if n - 30 ≤ x then (dRNTE (n - 1 - x) : ℝ) / 1000000000000000000000000000000000000 else 0) := by
  unfold hcolTE hBTE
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
    have hk : hNatTE n x ≤ hBNTE + dLNTE x := by
      unfold hNatTE dLNTE
      rw [he, hN]
      omega
    have hk' := nat_le_real hk
    push_cast at hk'
    rw [← add_div]
    exact div_le_div_of_nonneg_right hk' (by norm_num)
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
      have hk : hNatTE n x ≤ hBNTE + dRNTE (n - 1 - x) := by
        unfold hNatTE dRNTE
        rw [he, hN]
        omega
      have hk' := nat_le_real hk
      push_cast at hk'
      rw [← add_div]
      exact div_le_div_of_nonneg_right hk' (by norm_num)
    · rw [ite_eq_right hr, add_zero]
      have hk : hNatTE n x = hBNTE := by
        unfold hNatTE hBNTE epsTE
        rw [ite_eq_right (by omega), show nixTE x (n - 1 - x) = nixTE 30 30 by unfold nixTE; omega]
      rw [hk]

/-! ### Sums over the columns of a code -/

theorem natAbs_sub_eq (x z : ℕ) : ((x : ℤ) - z).natAbs = x - z + (z - x) := by
  omega

/-- A sum over the columns of a function of the distance to column `z < n` splits at `z`. -/
theorem sum_dist_split (f : ℕ → ℝ) {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, f ((x : ℤ) - z).natAbs =
      ∑ u ∈ range (z + 1), f u + ∑ u ∈ range (n - 1 - z + 1), f u - f 0 := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le z) hz.le, ← Finset.range_eq_Ico,
    Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ' (fun u => f u)]
  have h1 : ∑ x ∈ range z, f ((x : ℤ) - z).natAbs = ∑ u ∈ range z, f (u + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun u hu => ?_
    have := Finset.mem_range.1 hu
    congr 1
    omega
  have h2 : ∑ k ∈ range (n - z), f (((z + k : ℕ) : ℤ) - z).natAbs = ∑ u ∈ range (n - 1 - z + 1), f u := by
    rw [show n - 1 - z + 1 = n - z by omega]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  rw [h1, h2]
  ring

/-- The zone sums: the left zone, and the right zone read from the right side. -/
theorem sum_zoneL (g : ℕ → ℝ) {n : ℕ} (hn : 30 ≤ n) :
    ∑ x ∈ range n, (if x < 30 then g x else 0) = ∑ a ∈ range 30, g a := by
  rw [← Finset.sum_range_add_sum_Ico _ hn]
  rw [Finset.sum_eq_zero (s := Finset.Ico 30 n) fun x hx => ite_eq_right (by
    have := (Finset.mem_Ico.1 hx).1
    omega), add_zero]
  exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx)

theorem sum_zoneR (g : ℕ → ℝ) {n : ℕ} (hn : 30 ≤ n) :
    ∑ x ∈ range n, (if n - 30 ≤ x then g (n - 1 - x) else 0) = ∑ b ∈ range 30, g b := by
  rw [← Finset.sum_range_reflect]
  have h : ∀ b ∈ range n, (if n - 30 ≤ n - 1 - b then g (n - 1 - (n - 1 - b)) else 0) =
      if b < 30 then g b else 0 := by
    intro b hb
    have := Finset.mem_range.1 hb
    by_cases h30 : b < 30
    · rw [ite_eq_left (by omega), ite_eq_left h30]
      congr 1
      omega
    · rw [ite_eq_right (by omega), ite_eq_right h30]
  rw [Finset.sum_congr rfl h]
  exact sum_zoneL g hn

/-! ### One side of a wide code -/

/-- The half landing bound `Jhalf = Σ_{u ≥ 0} Jq(u)`. -/
noncomputable def JhalfE : ℝ :=
  (∑ k ∈ range 12, (qUpE329 : ℝ) ^ k) * tYE + (qUpE329 : ℝ) ^ 12 * totE / (1 - (qUpE329 : ℝ))

/-- The exempt half landing bound `Σ_{u ≥ 0} Jf(u)`. -/
noncomputable def JhalfFE : ℝ := totE / (1 - (qUpE329 : ℝ))

theorem half_eq (d : ℕ) (hd : 11 ≤ d) :
    ∑ u ∈ range (d + 1), JqE u + (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) = JhalfE := by
  have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
  induction d, hd using Nat.le_induction with
  | base =>
    unfold JhalfE
    rw [Finset.sum_mul]
    have h : ∑ u ∈ range (11 + 1), JqE u = ∑ k ∈ range 12, (qUpE329 : ℝ) ^ k * tYE :=
      Finset.sum_congr rfl fun u hu => by
        unfold JqE
        rw [ite_eq_right (by have := Finset.mem_range.1 hu; omega)]
    rw [h]
  | succ d hd ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold JqE
    rw [ite_eq_left (by omega)]
    field_simp
    ring

theorem halfF_eq (d : ℕ) :
    ∑ u ∈ range (d + 1), JfE u + (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) = JhalfFE := by
  have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
  induction d with
  | zero =>
    unfold JhalfFE JfE
    simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul]
    field_simp
    ring
  | succ d ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold JfE
    field_simp
    ring_nf

theorem jbd_eq_half : 2 * JhalfE - JqE 0 = JbdE329 := by
  unfold JhalfE JqE JbdE329
  rw [ite_eq_right (by norm_num), totE_eq, tYE_eq, box_sum_eq11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem jfbd_eq_half : 2 * JhalfFE - JfE 0 = JFbdE329 := by
  have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
  unfold JhalfFE JfE JFbdE329
  rw [totE_eq]
  field_simp
  ring

/-! ### Bounds of the landing constants -/

theorem hBTE_nonneg : 0 ≤ hBTE := by
  unfold hBTE
  positivity

theorem jhalf_lowTE : (JHLTE : ℝ) / 1000000000000 ≤ JhalfE := by
  have h := (Rat.cast_le (K := ℝ)).2 jhalf_lowQ_TE
  push_cast at h
  unfold JhalfE totE tYE
  exact h

theorem jhalff_lowTE : (JHFLTE : ℝ) / 1000000000000 ≤ JhalfFE := by
  have h := (Rat.cast_le (K := ℝ)).2 jhalff_lowQ_TE
  push_cast at h
  unfold JhalfFE totE
  exact h

theorem jbd_lowTE : (JLTE : ℝ) / 1000000000000 ≤ JbdE329 := by
  have h := (Rat.cast_le (K := ℝ)).2 jbd_lowQ_TE
  push_cast at h
  unfold JbdE329
  rw [← totE_eq, ← tYE_eq]
  unfold totE tYE
  exact h

theorem jfbd_lowTE : (JFLTE : ℝ) / 1000000000000 ≤ JFbdE329 := by
  have h := (Rat.cast_le (K := ℝ)).2 jfbd_lowQ_TE
  push_cast at h
  unfold JFbdE329
  rw [← totE_eq]
  unfold totE
  exact h

/-! ### One side of a wide code -/

/-- **One side of a wide code** (jumps with `(R)`): from an exit column at distance `d` from a side, the bulk value
times the landing mass between the exit and the side plus the landing-weighted excess of the 30 columns of the side
zone is at most the bulk value times the half landing bound. -/
theorem side_TE (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 41 → hBNTE * ∑ u ∈ range (d + 1), lkTE pkJQTE u +
      ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dN a ≤ hBNTE * JHLTE)
    (hK3 : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * ((dN a : ℚ) / 1000000000000000000000000000000000000) ≤
      ((hBNTE : ℚ) / 1000000000000000000000000000000000000) * (qUpE329 ^ 30 / (1 - qUpE329))) (d : ℕ) :
    hBTE * ∑ u ∈ range (d + 1), JqE u +
      ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) ≤
    hBTE * JhalfE := by
  by_cases hd : d < 41
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JqE u ≤ (∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JqE_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) ≤
        (∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
          1000000000000000000000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JqE_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / 1000000000000000000000000000000000000 := by positivity
      calc JqE (a - d + (d - a)) * ((dN a : ℝ) / 1000000000000000000000000000000000000)
          ≤ (lkTE pkJQTE (a - d + (d - a)) : ℝ) / 1000000000000 *
            ((dN a : ℝ) / 1000000000000000000000000000000000000) := mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hBTE_nonneg
    have h5 := mul_le_mul_of_nonneg_left jhalf_lowTE hBTE_nonneg
    have h6 : hBTE * ((∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
          1000000000000000000000000000000000000000000000000 ≤ hBTE * ((JHLTE : ℝ) / 1000000000000) := by
      have := div_le_div_of_nonneg_right hk
        (by norm_num : (0 : ℝ) ≤ 1000000000000000000000000000000000000000000000000)
      unfold hBTE
      calc _ = ((hBNTE : ℝ) * ∑ u ∈ range (d + 1), (lkTE pkJQTE u : ℝ) +
            ∑ a ∈ range 30, (lkTE pkJQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
              1000000000000000000000000000000000000000000000000 := by ring
        _ ≤ ((hBNTE : ℝ) * (JHLTE : ℝ)) / 1000000000000000000000000000000000000000000000000 := this
        _ = _ := by ring
    linarith
  · have hh := half_eq d (by omega)
    have hEL : ∑ a ∈ range 30, JqE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) =
        (qUpE329 : ℝ) ^ (d - 29) * totE *
          ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / 1000000000000000000000000000000000000) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JqE
      rw [ite_eq_left (by omega), show ((a : ℤ) - d).natAbs = (d - 29) + (29 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hpos : (0 : ℝ) ≤ (qUpE329 : ℝ) ^ (d - 29) * totE := mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg
    have hm := mul_le_mul_of_nonneg_left hk hpos
    have hpow : (qUpE329 : ℝ) ^ (d - 29) * (qUpE329 : ℝ) ^ 30 = (qUpE329 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
    have key : (qUpE329 : ℝ) ^ (d - 29) * totE * ((hBNTE : ℝ) / 1000000000000000000000000000000000000 *
        ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ)))) =
        hBTE * ((qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ))) := by
      unfold hBTE
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JqE u = JhalfE - (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-- **One side of a wide code** (exempt jumps). -/
theorem side_FTE (dN : ℕ → ℕ)
    (hK2 : ∀ d : ℕ, d < 41 → hBNTE * ∑ u ∈ range (d + 1), lkTE pkJFQTE u +
      ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dN a ≤ hBNTE * JHFLTE)
    (hK3 : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * ((dN a : ℚ) / 1000000000000000000000000000000000000) ≤
      ((hBNTE : ℚ) / 1000000000000000000000000000000000000) * (qUpE329 ^ 30 / (1 - qUpE329))) (d : ℕ) :
    hBTE * ∑ u ∈ range (d + 1), JfE u +
      ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) ≤
    hBTE * JhalfFE := by
  by_cases hd : d < 41
  · have hk := nat_le_real (hK2 d hd)
    push_cast at hk
    have h1 : ∑ u ∈ range (d + 1), JfE u ≤ (∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ)) / 1000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun u hu => JfE_le u (by have := Finset.mem_range.1 hu; omega)
    have h2 : ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) ≤
        (∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
          1000000000000000000000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      rw [natAbs_sub_eq]
      have hj := JfE_le (a - d + (d - a)) (by omega)
      have hdn : (0 : ℝ) ≤ (dN a : ℝ) / 1000000000000000000000000000000000000 := by positivity
      calc JfE (a - d + (d - a)) * ((dN a : ℝ) / 1000000000000000000000000000000000000)
          ≤ (lkTE pkJFQTE (a - d + (d - a)) : ℝ) / 1000000000000 *
            ((dN a : ℝ) / 1000000000000000000000000000000000000) := mul_le_mul_of_nonneg_right hj hdn
        _ = _ := by ring
    have h4 := mul_le_mul_of_nonneg_left h1 hBTE_nonneg
    have h5 := mul_le_mul_of_nonneg_left jhalff_lowTE hBTE_nonneg
    have h6 : hBTE * ((∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ)) / 1000000000000) +
        (∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
          1000000000000000000000000000000000000000000000000 ≤ hBTE * ((JHFLTE : ℝ) / 1000000000000) := by
      have := div_le_div_of_nonneg_right hk
        (by norm_num : (0 : ℝ) ≤ 1000000000000000000000000000000000000000000000000)
      unfold hBTE
      calc _ = ((hBNTE : ℝ) * ∑ u ∈ range (d + 1), (lkTE pkJFQTE u : ℝ) +
            ∑ a ∈ range 30, (lkTE pkJFQTE (a - d + (d - a)) : ℝ) * (dN a : ℝ)) /
              1000000000000000000000000000000000000000000000000 := by ring
        _ ≤ ((hBNTE : ℝ) * (JHFLTE : ℝ)) / 1000000000000000000000000000000000000000000000000 := this
        _ = _ := by ring
    linarith
  · have hh := halfF_eq d
    have hEL : ∑ a ∈ range 30, JfE ((a : ℤ) - d).natAbs * ((dN a : ℝ) / 1000000000000000000000000000000000000) =
        (qUpE329 : ℝ) ^ (d - 29) * totE *
          ∑ a ∈ range 30, (qUpE329 : ℝ) ^ (29 - a) * ((dN a : ℝ) / 1000000000000000000000000000000000000) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.1 ha
      unfold JfE
      rw [show ((a : ℤ) - d).natAbs = (d - 29) + (29 - a) by omega, pow_add]
      ring
    have hk := (Rat.cast_le (K := ℝ)).2 hK3
    push_cast at hk
    have hpos : (0 : ℝ) ≤ (qUpE329 : ℝ) ^ (d - 29) * totE := mul_nonneg (pow_nonneg qE_nonneg _) totE_nonneg
    have hm := mul_le_mul_of_nonneg_left hk hpos
    have hpow : (qUpE329 : ℝ) ^ (d - 29) * (qUpE329 : ℝ) ^ 30 = (qUpE329 : ℝ) ^ (d + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hq1 : (1 : ℝ) - qUpE329 ≠ 0 := by linarith [qE_lt_one]
    have key : (qUpE329 : ℝ) ^ (d - 29) * totE * ((hBNTE : ℝ) / 1000000000000000000000000000000000000 *
        ((qUpE329 : ℝ) ^ 30 / (1 - (qUpE329 : ℝ)))) =
        hBTE * ((qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ))) := by
      unfold hBTE
      rw [← hpow]
      field_simp
    have hsum : ∑ u ∈ range (d + 1), JfE u = JhalfFE - (qUpE329 : ℝ) ^ (d + 1) * totE / (1 - (qUpE329 : ℝ)) := by
      linarith
    rw [hEL, hsum, mul_sub]
    linarith

/-! ### The row sums of the column transfer -/

/-- **Narrow codes** (fewer than 60 columns), jumps with `(R)`. -/
theorem row_narrowTE {n z : ℕ} (hn : n < 60) (hz : z < n) :
    ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JbdE329 := by
  have hk := nat_le_real (rowK1_TE n hn z hz)
  push_cast at hk
  have h1 : ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolTE n x ≤
      (∑ x ∈ range n, (lkTE pkJQTE (x - z + (z - x)) : ℝ) * (hNatTE n x : ℝ)) /
        1000000000000000000000000000000000000000000000000 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    rw [natAbs_sub_eq]
    have hj := JqE_le (x - z + (z - x)) (by omega)
    calc JqE (x - z + (z - x)) * hcolTE n x ≤ (lkTE pkJQTE (x - z + (z - x)) : ℝ) / 1000000000000 * hcolTE n x :=
          mul_le_mul_of_nonneg_right hj (hcolTE_nonneg n x)
      _ = _ := by
          unfold hcolTE
          ring
  have h3 := mul_le_mul_of_nonneg_left jbd_lowTE hBTE_nonneg
  have h4 : (∑ x ∈ range n, (lkTE pkJQTE (x - z + (z - x)) : ℝ) * (hNatTE n x : ℝ)) /
      1000000000000000000000000000000000000000000000000 ≤ hBTE * ((JLTE : ℝ) / 1000000000000) := by
    unfold hBTE
    calc _ ≤ ((hBNTE : ℝ) * (JLTE : ℝ)) / 1000000000000000000000000000000000000000000000000 :=
          div_le_div_of_nonneg_right hk (by norm_num)
      _ = _ := by ring
  linarith

/-- **Narrow codes**, exempt jumps. -/
theorem row_narrowFTE {n z : ℕ} (hn : n < 60) (hz : z < n) :
    ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JFbdE329 := by
  have hk := nat_le_real (rowK1f_TE n hn z hz)
  push_cast at hk
  have h1 : ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolTE n x ≤
      (∑ x ∈ range n, (lkTE pkJFQTE (x - z + (z - x)) : ℝ) * (hNatTE n x : ℝ)) /
        1000000000000000000000000000000000000000000000000 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    rw [natAbs_sub_eq]
    have hj := JfE_le (x - z + (z - x)) (by omega)
    calc JfE (x - z + (z - x)) * hcolTE n x ≤ (lkTE pkJFQTE (x - z + (z - x)) : ℝ) / 1000000000000 * hcolTE n x :=
          mul_le_mul_of_nonneg_right hj (hcolTE_nonneg n x)
      _ = _ := by
          unfold hcolTE
          ring
  have h3 := mul_le_mul_of_nonneg_left jfbd_lowTE hBTE_nonneg
  have h4 : (∑ x ∈ range n, (lkTE pkJFQTE (x - z + (z - x)) : ℝ) * (hNatTE n x : ℝ)) /
      1000000000000000000000000000000000000000000000000 ≤ hBTE * ((JFLTE : ℝ) / 1000000000000) := by
    unfold hBTE
    calc _ ≤ ((hBNTE : ℝ) * (JFLTE : ℝ)) / 1000000000000000000000000000000000000000000000000 :=
          div_le_div_of_nonneg_right hk (by norm_num)
      _ = _ := by ring
  linarith

/-- The column sum of a wide code against its side zones. -/
theorem wide_split (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) {n z : ℕ} (hn : 60 ≤ n) (hz : z < n) :
    ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolTE n x ≤
      hBTE * (∑ u ∈ range (z + 1), f u + ∑ u ∈ range (n - 1 - z + 1), f u - f 0) +
      ∑ a ∈ range 30, f ((a : ℤ) - z).natAbs * ((dLNTE a : ℝ) / 1000000000000000000000000000000000000) +
      ∑ b ∈ range 30, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs *
        ((dRNTE b : ℝ) / 1000000000000000000000000000000000000) := by
  have hstep : ∑ x ∈ range n, f ((x : ℤ) - z).natAbs * hcolTE n x ≤
      hBTE * ∑ x ∈ range n, f ((x : ℤ) - z).natAbs +
      ∑ x ∈ range n, (if x < 30 then f ((x : ℤ) - z).natAbs *
        ((dLNTE x : ℝ) / 1000000000000000000000000000000000000) else 0) +
      ∑ x ∈ range n, (if n - 30 ≤ x then f ((x : ℤ) - z).natAbs *
        ((dRNTE (n - 1 - x) : ℝ) / 1000000000000000000000000000000000000) else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hcol_wide hn (Finset.mem_range.1 hx)) (hf ((x : ℤ) - z).natAbs)
    refine h.trans (le_of_eq ?_)
    split_ifs <;> ring
  have hL := sum_zoneL (fun a => f ((a : ℤ) - z).natAbs * ((dLNTE a : ℝ) / 1000000000000000000000000000000000000))
    (by omega : 30 ≤ n)
  have hR : ∑ x ∈ range n, (if n - 30 ≤ x then f ((x : ℤ) - z).natAbs *
      ((dRNTE (n - 1 - x) : ℝ) / 1000000000000000000000000000000000000) else 0) =
      ∑ b ∈ range 30, f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs *
        ((dRNTE b : ℝ) / 1000000000000000000000000000000000000) := by
    rw [← sum_zoneR (fun b => f ((b : ℤ) - (n - 1 - z : ℕ)).natAbs *
      ((dRNTE b : ℝ) / 1000000000000000000000000000000000000)) (by omega : 30 ≤ n)]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.1 hx
    split_ifs with h
    · rw [show ((x : ℤ) - z).natAbs = (((n - 1 - x : ℕ) : ℤ) - (n - 1 - z : ℕ)).natAbs by omega]
    · rfl
  rw [hL, hR, sum_dist_split f hz] at hstep
  exact hstep

/-- **Wide codes** (at least 60 columns), jumps with `(R)`. -/
theorem row_wideTE {n z : ℕ} (hn : 60 ≤ n) (hz : z < n) :
    ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JbdE329 := by
  have hs := wide_split JqE JqE_nonneg hn hz
  have hsL := side_TE dLNTE rowK2L_TE rowK3L_TE z
  have hsR := side_TE dRNTE rowK2R_TE rowK3R_TE (n - 1 - z)
  rw [← jbd_eq_half]
  have e : hBTE * (∑ u ∈ range (z + 1), JqE u + ∑ u ∈ range (n - 1 - z + 1), JqE u - JqE 0) =
      hBTE * ∑ u ∈ range (z + 1), JqE u + hBTE * ∑ u ∈ range (n - 1 - z + 1), JqE u - hBTE * JqE 0 := by ring
  rw [e] at hs
  linarith

/-- **Wide codes**, exempt jumps. -/
theorem row_wideFTE {n z : ℕ} (hn : 60 ≤ n) (hz : z < n) :
    ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JFbdE329 := by
  have hs := wide_split JfE JfE_nonneg hn hz
  have hsL := side_FTE dLNTE rowK2fL_TE rowK3L_TE z
  have hsR := side_FTE dRNTE rowK2fR_TE rowK3R_TE (n - 1 - z)
  rw [← jfbd_eq_half]
  have e : hBTE * (∑ u ∈ range (z + 1), JfE u + ∑ u ∈ range (n - 1 - z + 1), JfE u - JfE 0) =
      hBTE * ∑ u ∈ range (z + 1), JfE u + hBTE * ∑ u ∈ range (n - 1 - z + 1), JfE u - hBTE * JfE 0 := by ring
  rw [e] at hs
  linarith

/-- **The column row sums at every width**: from every exit column `z` of a code with `n` columns, the landing bound
times the column values sums to at most `h_B · JbdE329`. -/
theorem row_colTE {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JqE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JbdE329 := by
  by_cases hn : n < 60
  · exact row_narrowTE hn hz
  · exact row_wideTE (by omega) hz

theorem row_colFTE {n z : ℕ} (hz : z < n) :
    ∑ x ∈ range n, JfE ((x : ℤ) - z).natAbs * hcolTE n x ≤ hBTE * JFbdE329 := by
  by_cases hn : n < 60
  · exact row_narrowFTE hn hz
  · exact row_wideFTE (by omega) hz

/-- **The row sums of `K' = J F` at `κ = 3`** on every code: over any finite set of landing roots at block distance
`≥ 12` from the exit `c`, the jump weight times the root's level times its family factor sums to at most
`h_B · JbdE329` (`h_B = 3.29e-4 · F(30, 30)`, the bulk value). -/
theorem rowsum_TE (c : G.Block) (S : Finset G.Block) (hS : ∀ e ∈ S, 12 ≤ G.blockDist c e) :
    ∑ e ∈ S, jwE329 c e * (epsB G 3 3.29e-4 e * FcTE G e) ≤ hBTE * JbdE329 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsFc_eq]]
  exact (landing_colTE c S hS (hcolTE G.nx) (hcolTE_nonneg G.nx)).trans (row_colTE c.1.isLt)

/-- **The row sums of `K' = J F` at `κ = 3`**, exempt jumps (no distance condition): at most `h_B · JFbdE329`. -/
theorem rowsum_fullTE (c : G.Block) (S : Finset G.Block) :
    ∑ e ∈ S, jwE329 c e * (epsB G 3 3.29e-4 e * FcTE G e) ≤ hBTE * JFbdE329 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsFc_eq]]
  exact (landing_col_fullTE c S (hcolTE G.nx) (hcolTE_nonneg G.nx)).trans (row_colFTE c.1.isLt)

theorem hBTE_le : hBTE ≤ 6.633911e-5 := by
  have h : hBNTE ≤ 66339110000000000000000000000000 := by decide +kernel
  have h' := nat_le_real h
  unfold hBTE
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h' ⊢
  linarith

/-- **The row-sum bound at `κ = 3`**: `r = JbdE329 · e^{λ off} · h_B ≤ 0.7697 ≤ 0.9` (`λ = 0.03`, `off = 24.6`). -/
theorem r_TE : JbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ 0.7697 := by
  have h1 := Jbd_leE329
  have h2 := exp_off_leE329
  have h3 := hBTE_le
  have hJ0 : 0 ≤ JbdE329 := JbdE329_nonneg
  have hB0 := hBTE_nonneg
  calc JbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ 5546.4 * 2.0918 * 6.633911e-5 :=
        mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)) h3 hB0 (by norm_num)
    _ ≤ 0.7697 := by norm_num

/-- The exempt row-sum bound: `r1 = JFbdE329 · e^{λ off} · h_B ≤ 0.8225`. -/
theorem r1_TE : JFbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ 0.8225 := by
  have h1 := JFbd_leE329
  have h2 := exp_off_leE329
  have h3 := hBTE_le
  have hB0 := hBTE_nonneg
  calc JFbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ 5926.8 * 2.0918 * 6.633911e-5 :=
        mul_le_mul (mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)) h3 hB0 (by norm_num)
    _ ≤ 0.8225 := by norm_num

theorem r_TE_le : JbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ 0.9 := r_TE.trans (by norm_num)

end S3Geom

end QECML
