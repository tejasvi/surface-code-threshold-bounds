import QECML.TwoD.STSpec
import QECML.TwoD.STk.Tab
import QECML.TwoD.T2Stack
import QECML.TwoD.T2FacT354
import QECML.TwoD.T2ColFam

/-!
# Stacked T2*: from one-move sums over blocks to the kernel's sums

At `κ = 869/181`, `ε_b = 3.62e-4`, a block in column `x` of a code with `n` block columns has the level numerator
`epsN x (n - 1 - x)` (`epsB_eq_ST`) and the value class `vixB` (distances to the two sides, capped at `50`). A one-move
sum from a block `cur` over the blocks `b` at offset `6 ≤ |b - cur|∞ ≤ 10` of a function of the offset and of the
column of `b` is at most the same sum over the offsets of `offBox 6 10` whose column stays in the code
(`sum_offsets_tr`), which is a double sum over `p, q < 21` (`sum_offBox_range`); with the tracked lookups `wlN`
(packed table inside the box `|w|∞ ≤ 11`, far value outside) it is the kernel's sum at the step class of `cur`:

* `walk_steps`: the walk steps, `≤ sumW / 10¹⁸`;
* `tilt_steps`: the tilted steps with the per-block T2 weights, `≤ sumQ / 10³⁰` (tilt bounds `tnPk`, kernel);
* `colred_N_ST`, `colred_T_ST`: untracked column sums (`sumC`) at any cap `≥ 50 + A` (column coefficients `n0Pk`,
  `n1Pk`, `t0Pk`, `t1Pk`, kernel).
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-! ### Classes, levels and tracked lookups -/

/-- The value class index of a block (distances to the two sides, capped at `50`). -/
def vixB (G : S3Geom) (b : G.Block) : ℕ := STk.vix b.1.val (G.nx - 1 - b.1.val)

/-- The step class index of a block (distances to the two sides, capped at `60`). -/
def sixB (G : S3Geom) (b : G.Block) : ℕ := STk.six b.1.val (G.nx - 1 - b.1.val)

/-- The box index of a displacement `u` with `|u|∞ ≤ 11`. -/
def bix (u : ℤ × ℤ) : ℕ := (u.1 + 11).toNat * 23 + (u.2 + 11).toNat

/-- **The tracked lookup**: the packed table `T c` at the displacement `w` inside the box `|w|∞ ≤ 11`, the far value
`F c` outside. -/
def wlN (T F : ℕ → ℕ) (w : ℤ × ℤ) (c : ℕ) : ℕ := if linf w ≤ 11 then STk.lk (T c) (bix w + 1) else F c

/-- The level of an in-code column at `κ = 869/181`, `ε_b = 3.62e-4`. -/
theorem epsC_eq_ST {n : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < n) :
    epsC n (869/181) 3.62e-4 x = (STk.epsN x.toNat (n - 1 - x.toNat) : ℝ) / 1000000 := by
  have hx : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  unfold epsC
  rw [STk.epsN_eq]
  by_cases h : x.toNat < 3 ∨ n - 1 - x.toNat < 3
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    norm_num
  · rw [ite_eq_right h, ite_eq_right (by omega)]
    norm_num

/-- The level of a block. -/
theorem epsB_eq_ST (b : G.Block) :
    epsB G (869/181) 3.62e-4 b = (STk.epsN b.1.val (G.nx - 1 - b.1.val) : ℝ) / 1000000 := by
  unfold epsB
  rw [epsC_eq_ST (by positivity) (by exact_mod_cast b.1.isLt), Int.toNat_natCast]

theorem epsB_ST_nonneg (b : G.Block) : 0 ≤ epsB G (869/181) 3.62e-4 b := epsC_nonneg (by norm_num) (by norm_num) _

theorem mem_offBox_ST {cur b : G.Block} (h1 : 6 ≤ G.blockDist cur b) (h2 : G.blockDist cur b ≤ 10) :
    disp cur b ∈ offBox 6 10 := by
  rw [blockDist_eq_linf] at h1 h2
  simp only [linf, max_le_iff, le_max_iff] at h1 h2
  simp only [offBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, le_max_iff]
  omega

/-! ### One-move sums by offsets -/

/-- **One-move sums by offsets**: over the blocks `b` at offset `D ≤ |b - cur|∞ ≤ A`, a nonnegative function of the
offset and of the column of `b` sums to at most its sum over the offsets of `offBox D A` whose column stays in the
code. -/
theorem sum_offsets_tr (D A : ℕ) (F : ℤ × ℤ → ℕ → ℝ) (hF : ∀ v z, 0 ≤ F v z) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), F (disp cur b) b.1.val ≤
      ∑ v ∈ offBox D A, if 0 ≤ (cur.1.val : ℤ) + v.1 ∧ (cur.1.val : ℤ) + v.1 < G.nx then
        F v ((cur.1.val : ℤ) + v.1).toNat else 0 := by
  set S := univ.filter (fun b : G.Block => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A) with hS
  have hinj : Set.InjOn (fun b : G.Block => disp cur b) (S : Set G.Block) := fun b _ b' _ h => by
    simp only [disp, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  set P : Finset (ℤ × ℤ) :=
    (offBox D A).filter (fun v => 0 ≤ (cur.1.val : ℤ) + v.1 ∧ (cur.1.val : ℤ) + v.1 < G.nx) with hP
  have hsub : S.image (fun b => disp cur b) ⊆ P := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    rw [hS, Finset.mem_filter] at hb
    obtain ⟨h1, h2⟩ := hb.2
    rw [blockDist_eq_linf] at h1 h2
    have hb1 := b.1.isLt
    simp only [linf, disp, le_max_iff, max_le_iff] at h1 h2
    simp only [hP, offBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, disp, le_max_iff]
    omega
  have hterm : ∀ b ∈ S, F (disp cur b) b.1.val =
      (fun v : ℤ × ℤ => F v ((cur.1.val : ℤ) + v.1).toNat) (disp cur b) := by
    intro b _
    simp only [disp]
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := fun v : ℤ × ℤ => F v ((cur.1.val : ℤ) + v.1).toNat) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hF _ _).trans (le_of_eq ?_)
  rw [hP, Finset.sum_filter]

/-- `offBox D A` as a double sum over `p, q < 2A + 1` (offset `(p - A, q - A)`). -/
theorem sum_offBox_range (D A : ℕ) (f : ℤ × ℤ → ℝ) :
    ∑ v ∈ offBox D A, f v = ∑ p ∈ range (2 * A + 1), ∑ q ∈ range (2 * A + 1),
      if D ≤ max ((p : ℤ) - A).natAbs ((q : ℤ) - A).natAbs then f ((p : ℤ) - A, (q : ℤ) - A) else 0 := by
  have himg : Finset.Icc (-(A : ℤ)) A = (range (2 * A + 1)).image (fun j : ℕ => (j : ℤ) - A) := by
    ext dx
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      exact ⟨(dx + A).toNat, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hinj : Set.InjOn (fun j : ℕ => (j : ℤ) - A) (range (2 * A + 1) : Set ℕ) := fun j _ j' _ h => by
    simp only at h
    omega
  unfold offBox
  rw [Finset.sum_filter, Finset.sum_product, himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_image hinj]

/-! ### The walk steps and the tilted steps -/

/-- **The walk term at the step class of a column** `x` of a code with `n` columns: for the displacement `(i, j)` and
the offset `(p, q)`, the kernel's term is the neighbour's level times the tracked lookup at `u + v` when the offset
lies in `offBox 6 10` and its column in the code, `0` otherwise. -/
theorem tW_col (tw w0 : ℕ → ℕ) {n x : ℕ} (i j : ℕ) {p q : ℕ} (hx : x < n) (hp : p < 21) (hq : q < 21) :
    STk.tW tw w0 (min x 60) (min (n - 1 - x) 60) i j p q =
      if 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10 then
        STk.epsN (x + p - 10) (n - 1 - (x + p - 10)) *
          wlN tw w0 ((i : ℤ) - 11 + ((p : ℤ) - 10), (j : ℤ) - 11 + ((q : ℤ) - 10))
            (STk.vix (x + p - 10) (n - 1 - (x + p - 10)))
      else 0 := by
  rw [STk.tW_eq]
  have hc : (¬ (5 ≤ p ∧ p ≤ 15 ∧ 5 ≤ q ∧ q ≤ 15) ∧ (10 ≤ min x 60 + p ∧ p ≤ min (n - 1 - x) 60 + 10)) ↔
      (6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10) := by
    simp only [le_max_iff]
    omega
  by_cases h : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10
  · rw [ite_eq_left (hc.2 h), ite_eq_left h]
    have he : STk.epsN (min x 60 + p - 10) (min (n - 1 - x) 60 + 10 - p) =
        STk.epsN (x + p - 10) (n - 1 - (x + p - 10)) := by
      rw [STk.epsN_eq, STk.epsN_eq]
      by_cases h1 : x + p - 10 < 3 ∨ n - 1 - (x + p - 10) < 3
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have hv : STk.vix (min x 60 + p - 10) (min (n - 1 - x) 60 + 10 - p) =
        STk.vix (x + p - 10) (n - 1 - (x + p - 10)) := by
      rw [STk.vix_eq, STk.vix_eq]
      omega
    rw [he, hv]
    congr 1
    unfold wlN
    by_cases hb : (10 ≤ i + p ∧ i + p ≤ 32) ∧ (10 ≤ j + q ∧ j + q ≤ 32)
    · rw [ite_eq_left hb, ite_eq_left (by simp only [linf, max_le_iff]; omega)]
      unfold bix
      congr 1
      omega
    · rw [ite_eq_right hb, ite_eq_right (by simp only [linf, max_le_iff]; omega)]
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h]

/-- The tilted step term at the step class of a column, as `tW_col` with the tilt bound of the offset. -/
theorem tQ_col (tq qf : ℕ → ℕ) (tn : ℕ) {n x : ℕ} (i j : ℕ) {p q : ℕ} (hx : x < n) (hp : p < 21) (hq : q < 21) :
    STk.tQ tq qf tn (min x 60) (min (n - 1 - x) 60) i j p q =
      if 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10 then
        STk.epsN (x + p - 10) (n - 1 - (x + p - 10)) * STk.lk tn (p * 21 + q) *
          wlN tq qf ((i : ℤ) - 11 + ((p : ℤ) - 10), (j : ℤ) - 11 + ((q : ℤ) - 10))
            (STk.vix (x + p - 10) (n - 1 - (x + p - 10)))
      else 0 := by
  have hW := tW_col tq qf i j hx hp hq
  rw [STk.tW_eq] at hW
  rw [STk.tQ_eq]
  by_cases h : ¬ (5 ≤ p ∧ p ≤ 15 ∧ 5 ≤ q ∧ q ≤ 15) ∧ (10 ≤ min x 60 + p ∧ p ≤ min (n - 1 - x) 60 + 10)
  · rw [ite_eq_left h] at hW ⊢
    by_cases h2 : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10
    · rw [ite_eq_left h2] at hW ⊢
      rw [mul_comm (STk.epsN _ _) (STk.lk tn _), mul_assoc, hW, ← mul_assoc, mul_comm (STk.lk tn _)]
    · rw [ite_eq_right h2] at hW ⊢
      rw [mul_comm (STk.epsN _ _) (STk.lk tn _), mul_assoc, hW, mul_zero]
  · rw [ite_eq_right h] at hW ⊢
    have h2 : ¬ (6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ x + p ∧ x + p < n + 10) := by
      intro h2
      apply h
      simp only [le_max_iff] at h2
      omega
    rw [ite_eq_right h2]

/-- **The walk steps** from a block `cur` at displacement `u` (`|u|∞ ≤ 11`): the levels of the blocks at offset
`6 ≤ |b - cur|∞ ≤ 10` times the tracked lookups at `u + (b - cur)` sum to at most the kernel's `sumW` at the step
class of `cur`, `· 10⁻¹⁸`. -/
theorem walk_steps (tw w0 : ℕ → ℕ) {u : ℤ × ℤ} (hu : linf u ≤ 11) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      epsB G (869/181) 3.62e-4 b * ((wlN tw w0 (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) ≤
    (STk.sumW tw w0 (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) (u.1 + 11).toNat (u.2 + 11).toNat : ℝ) /
      1000000000000000000 := by
  have hu' : u.1.natAbs ≤ 11 ∧ u.2.natAbs ≤ 11 := by simpa only [linf, max_le_iff] using hu
  set F : ℤ × ℤ → ℕ → ℝ := fun v z => (STk.epsN z (G.nx - 1 - z) : ℝ) / 1000000 *
    ((wlN tw w0 (u + v) (STk.vix z (G.nx - 1 - z)) : ℝ) / 1000000000000) with hF
  have h1 : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      epsB G (869/181) 3.62e-4 b * ((wlN tw w0 (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) =
        F (disp cur b) b.1.val := by
    intro b _
    rw [epsB_eq_ST]
    rfl
  rw [Finset.sum_congr rfl h1]
  refine (sum_offsets_tr 6 10 F (fun v z => by positivity) cur).trans (le_of_eq ?_)
  rw [sum_offBox_range, STk.sumW_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hp' := Finset.mem_range.1 hp
  have hq' := Finset.mem_range.1 hq
  rw [tW_col tw w0 _ _ cur.1.isLt hp' hq']
  simp only [Nat.cast_ofNat]
  by_cases hc : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ cur.1.val + p ∧
      cur.1.val + p < G.nx + 10
  · rw [ite_eq_left hc.1, ite_eq_left (by omega), ite_eq_left hc]
    have hz : ((cur.1.val : ℤ) + ((p : ℤ) - 10)).toNat = cur.1.val + p - 10 := by omega
    have hw : u + ((p : ℤ) - 10, (q : ℤ) - 10) =
        (((u.1 + 11).toNat : ℤ) - 11 + ((p : ℤ) - 10), ((u.2 + 11).toNat : ℤ) - 11 + ((q : ℤ) - 10)) := by
      ext <;> simp <;> omega
    simp only [hF]
    rw [hz, hw]
    push_cast
    ring
  · rw [ite_eq_right hc]
    by_cases hb0 : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs
    · rw [ite_eq_left hb0, ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right hb0]
      simp

/-- The tilt bounds of the offsets of `offBox 6 10`: `Wbd(|v|₁, v_y) ≤ tnPk(v) · 10⁻¹²` (kernel). -/
theorem tilt_check_ST : ∀ v ∈ offBox 6 10, WbdT354 (v.1.natAbs + v.2.natAbs) v.2 ≤
    (STk.lk STk.tnPk ((v.1 + 10).toNat * 21 + (v.2 + 10).toNat) : ℚ) / 1000000000000 := by
  decide +kernel

/-- The per-block T2 weight of a step is at most the level times the tilt bound of the offset. -/
theorem t2gG_step_le_ST {cur b : G.Block} (h1 : 6 ≤ G.blockDist cur b) (h2 : G.blockDist cur b ≤ 10) :
    t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) ≤ epsB G (869/181) 3.62e-4 b *
      ((STk.lk STk.tnPk (((disp cur b).1 + 10).toNat * 21 + ((disp cur b).2 + 10).toNat) : ℝ) / 1000000000000) := by
  have hq := tilt_check_ST _ (mem_offBox_ST h1 h2)
  have hq' : ((WbdT354 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) ≤
      (((STk.lk STk.tnPk (((disp cur b).1 + 10).toNat * 21 + ((disp cur b).2 + 10).toNat) : ℚ) /
        1000000000000 : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hq'
  exact mul_le_mul_of_nonneg_left ((t2g_step_leT354 cur b).trans hq') (epsB_ST_nonneg b)

/-- **The tilted steps** from a block `cur` at displacement `u` (`|u|∞ ≤ 11`): the per-block T2 weights of the steps
times the tracked lookups at `u + (b - cur)` sum to at most the kernel's `sumQ` at the step class of `cur`,
`· 10⁻³⁰`. -/
theorem tilt_steps (tq qf : ℕ → ℕ) {u : ℤ × ℤ} (hu : linf u ≤ 11) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) *
        ((wlN tq qf (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) ≤
    (STk.sumQ tq qf STk.tnPk (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) (u.1 + 11).toNat
      (u.2 + 11).toNat : ℝ) / 1000000000000000000000000000000 := by
  have hu' : u.1.natAbs ≤ 11 ∧ u.2.natAbs ≤ 11 := by simpa only [linf, max_le_iff] using hu
  set F : ℤ × ℤ → ℕ → ℝ := fun v z => (STk.epsN z (G.nx - 1 - z) : ℝ) / 1000000 *
    ((STk.lk STk.tnPk ((v.1 + 10).toNat * 21 + (v.2 + 10).toNat) : ℝ) / 1000000000000) *
    ((wlN tq qf (u + v) (STk.vix z (G.nx - 1 - z)) : ℝ) / 1000000000000) with hF
  have h1 : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) *
        ((wlN tq qf (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) ≤ F (disp cur b) b.1.val := by
    intro b hb
    rw [Finset.mem_filter] at hb
    have ht := t2gG_step_le_ST hb.2.1 hb.2.2
    rw [epsB_eq_ST] at ht
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  refine (Finset.sum_le_sum h1).trans ((sum_offsets_tr 6 10 F (fun v z => by positivity) cur).trans (le_of_eq ?_))
  rw [sum_offBox_range, STk.sumQ_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hp' := Finset.mem_range.1 hp
  have hq' := Finset.mem_range.1 hq
  rw [tQ_col tq qf STk.tnPk _ _ cur.1.isLt hp' hq']
  simp only [Nat.cast_ofNat]
  by_cases hc : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs ∧ 10 ≤ cur.1.val + p ∧
      cur.1.val + p < G.nx + 10
  · rw [ite_eq_left hc.1, ite_eq_left (by omega), ite_eq_left hc]
    have hz : ((cur.1.val : ℤ) + ((p : ℤ) - 10)).toNat = cur.1.val + p - 10 := by omega
    have hw : u + ((p : ℤ) - 10, (q : ℤ) - 10) =
        (((u.1 + 11).toNat : ℤ) - 11 + ((p : ℤ) - 10), ((u.2 + 11).toNat : ℤ) - 11 + ((q : ℤ) - 10)) := by
      ext <;> simp <;> omega
    have hi : (((p : ℤ) - 10) + 10).toNat * 21 + (((q : ℤ) - 10) + 10).toNat = p * 21 + q := by omega
    simp only [hF]
    rw [hz, hw, hi]
    push_cast
    ring
  · rw [ite_eq_right hc]
    by_cases hb0 : 6 ≤ max ((p : ℤ) - 10).natAbs ((q : ℤ) - 10).natAbs
    · rw [ite_eq_left hb0, ite_eq_right (by omega)]
      simp
    · rw [ite_eq_right hb0]
      simp

end S3Geom

end QECML
