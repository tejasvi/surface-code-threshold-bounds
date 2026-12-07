import QECML.TwoD.T2ColRowG
import QECML.TwoD.T2ColTabQ

/-!
# Type-dependent levels: route words and the top part at `κ = 3`

* `GWsumE_le_blk`: the route-word sums of `T2GenE` are at most any nonnegative block-dependent values that satisfy the
  Bellman inequality of the grammar `GState` at every block.
* `route_noB_TE`: route words that may not end right after a link (the bottom routes), each move at the level of its
  block: at most the after-mark values `PA`, `PB`, `PC` of the class of the start column.
* `route_any_TE`: route words with any ending (the top routes): at most `QA`, `QB`, `QC`.
* `top_rowTE`, `top_row_fullTE`: a jump to a top root, the root's level and its any-ending route value sum to at
  most `ε_b QA(30, 30) · JbdE329` (resp. `JFbdE329`) on every code.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- **Route-word sums with block-dependent values**: nonnegative values `Vv` with the Bellman inequality of the
grammar at every block bound `GWsumE`. -/
theorem GWsumE_le_blk {D A0 A1 : ℕ} {g : G.Block → G.Move → ℝ} {e : GState → ℝ} (hg : ∀ cur m, 0 ≤ g cur m)
    (Vv : GState → G.Block → ℝ) (hV0 : ∀ X cur, 0 ≤ Vv X cur)
    (hV : ∀ X cur, e X + ∑ m : G.Move, (if allowed D A0 A1 X cur m then g cur m * Vv (nextSt m) (nextBlk cur m)
      else 0) ≤ Vv X cur) :
    ∀ (N : ℕ) (X : GState) (cur : G.Block), GWsumE D A0 A1 g e N X cur ≤ Vv X cur := by
  intro N
  induction N with
  | zero =>
    intro X cur
    have h := hV X cur
    have hs : 0 ≤ ∑ m : G.Move, (if allowed D A0 A1 X cur m then g cur m * Vv (nextSt m) (nextBlk cur m) else 0) :=
      Finset.sum_nonneg fun m _ => by
        split_ifs
        · exact mul_nonneg (hg cur m) (hV0 _ _)
        · exact le_rfl
    show e X ≤ Vv X cur
    linarith
  | succ N ih =>
    intro X cur
    refine le_trans ?_ (hV X cur)
    show e X + ∑ m : G.Move, _ ≤ _
    refine add_le_add le_rfl (Finset.sum_le_sum fun m _ => ?_)
    split_ifs
    · exact mul_le_mul_of_nonneg_left (ih _ _) (hg cur m)
    · exact le_rfl

theorem gst_split_A (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) :
    ∑ m : G.Move, (if allowed D A0 A1 .A cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.step b) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), F (.link b) := by
  rw [sum_move (fun m => if allowed D A0 A1 .A cur m then F m else 0)]
  rw [sum_ite_filterTE (fun b => allowed D A0 A1 .A cur (.step b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl),
    sum_ite_filterTE (fun b => allowed D A0 A1 .A cur (.link b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) (fun b => Iff.rfl),
    sum_ite_falseTE (fun b => allowed D A0 A1 .A cur (.leaf b)) (fun b h => h), add_zero]

theorem gst_split_B (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) :
    ∑ m : G.Move, (if allowed D A0 A1 .B cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.step b) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.leaf b) := by
  rw [sum_move (fun m => if allowed D A0 A1 .B cur m then F m else 0)]
  rw [sum_ite_filterTE (fun b => allowed D A0 A1 .B cur (.step b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl),
    sum_ite_falseTE (fun b => allowed D A0 A1 .B cur (.link b)) (fun b h => h),
    sum_ite_filterTE (fun b => allowed D A0 A1 .B cur (.leaf b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl), add_zero]

theorem gst_split_C (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) :
    ∑ m : G.Move, (if allowed D A0 A1 .C cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), F (.link b) := by
  rw [sum_move (fun m => if allowed D A0 A1 .C cur m then F m else 0)]
  rw [sum_ite_falseTE (fun b => allowed D A0 A1 .C cur (.step b)) (fun b h => h),
    sum_ite_filterTE (fun b => allowed D A0 A1 .C cur (.link b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) (fun b => Iff.rfl),
    sum_ite_falseTE (fun b => allowed D A0 A1 .C cur (.leaf b)) (fun b h => h), zero_add, add_zero]

/-- The after-mark tables by route state (the route values with no end after a link). -/
def tabPGTE : GState → ℕ
  | .A => tabPATE
  | .B => tabPBTE
  | .C => tabPCTE

/-- The any-ending route tables by route state. -/
def tabQGTE : GState → ℕ
  | .A => tabQATE
  | .B => tabQBTE
  | .C => tabQCTE

/-- **Bottom route words at `κ = 3`**: route words that may not end right after a link, each move at the level of its
block, sum to at most the after-mark value of the class of the start column. -/
theorem route_noB_TE (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG (epsB G 3 3.29e-4) 0.0315 0.015)
      (fun X => match X with | .A => 1 | .B => 0 | .C => 1) N X cur ≤ valTE G (tabPGTE X) cur := by
  refine GWsumE_le_blk (t2gG_nonneg epsB3_nonneg _ _) (fun X b => valTE G (tabPGTE X) b)
    (fun X b => valTE_nonneg _ _) (fun X cur => ?_) N X cur
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases X with
  | A =>
    rw [gst_split_A]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabPATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabPBTE b) ≤ valTE G tabPATE cur
    rw [sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_T0 cur (lkTE tabPATE)
    have h2 := red_T1 cur (lkTE tabPBTE)
    have hc := nat_le_real (chkPATE _ ha _ hb)
    push_cast at hc
    linarith
  | B =>
    rw [gst_split_B]
    show (0 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabPATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabPCTE cur) ≤ valTE G tabPBTE cur
    rw [zero_add, sum_valTE, ← Finset.sum_mul, valTE_cur, valTE_cur]
    have h1 := red_T0 cur (lkTE tabPATE)
    have h2 := red_L0 cur
    have hc := nat_le_real (chkPBTE _ ha _ hb)
    push_cast at hc
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (lkTE tabPCTE
      (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51))) : (0 : ℝ) ≤ _)
    nlinarith
  | C =>
    rw [gst_split_C]
    show (1 : ℝ) + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabPBTE b ≤ valTE G tabPCTE cur
    rw [sum_valTE, valTE_cur]
    have h2 := red_T1 cur (lkTE tabPBTE)
    have hc := nat_le_real (chkPCTE _ ha _ hb)
    push_cast at hc
    linarith

/-- **Top route words at `κ = 3`**: route words with any ending, each move at the level of its block, sum to at most
the any-ending value of the class of the start column. -/
theorem route_any_TE (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) (fun _ => 1) N X cur ≤
      valTE G (tabQGTE X) cur := by
  refine GWsumE_le_blk (t2gG_nonneg epsB3_nonneg _ _) (fun X b => valTE G (tabQGTE X) b)
    (fun X b => valTE_nonneg _ _) (fun X cur => ?_) N X cur
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases X with
  | A =>
    rw [gst_split_A]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabQATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabQBTE b) ≤ valTE G tabQATE cur
    rw [sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_T0 cur (lkTE tabQATE)
    have h2 := red_T1 cur (lkTE tabQBTE)
    have hc := nat_le_real (chkQATE _ ha _ hb)
    push_cast at hc
    linarith
  | B =>
    rw [gst_split_B]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabQATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabQCTE cur) ≤ valTE G tabQBTE cur
    rw [sum_valTE, ← Finset.sum_mul, valTE_cur, valTE_cur]
    have h1 := red_T0 cur (lkTE tabQATE)
    have h2 := red_L0 cur
    have hc := nat_le_real (chkQBTE _ ha _ hb)
    push_cast at hc
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (lkTE tabQCTE
      (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51))) : (0 : ℝ) ≤ _)
    nlinarith
  | C =>
    rw [gst_split_C]
    show (1 : ℝ) + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabQBTE b ≤ valTE G tabQCTE cur
    rw [sum_valTE, valTE_cur]
    have h2 := red_T1 cur (lkTE tabQBTE)
    have hc := nat_le_real (chkQCTE _ ha _ hb)
    push_cast at hc
    linarith

/-! ### The top part -/

theorem rowChecksQ : RowChecks (lkTE tabQATE) :=
  ⟨rowQK1_TE, rowQK2L_TE, rowQK2R_TE, rowQK3L_TE, rowQK3R_TE⟩

theorem rowChecksFQ : RowChecksF (lkTE tabQATE) :=
  ⟨rowQK1f_TE, rowQK2fL_TE, rowQK2fR_TE, rowQK3L_TE, rowQK3R_TE⟩

/-- A top root's level times its any-ending route value is the generic column value of `QA` at scale `10²¹`. -/
theorem epsQ_eq (e : G.Block) :
    epsB G 3 3.29e-4 e * valTE G tabQATE e = hcolG (lkTE tabQATE) 1000000000000000000000 G.nx e.1.val := by
  have h0 : (0 : ℤ) ≤ (e.1.val : ℤ) := Int.natCast_nonneg _
  have h1 : (e.1.val : ℤ) < G.nx := by exact_mod_cast e.1.isLt
  unfold valTE hcolG hNatG clsTE
  rw [epsB, epsC_eq_epsTE h0 h1, Int.toNat_natCast]
  push_cast
  ring

/-- The bulk top value `ε_b QA(30, 30)`. -/
noncomputable def hBQTE : ℝ := hBG (lkTE tabQATE) 1000000000000000000000

/-- **The top row sums at `κ = 3`** (jumps with `(R)`): over any finite set of top roots at block distance `≥ 12`
from the exit, the jump weight times the root's level times its any-ending route value sums to at most
`ε_b QA(30, 30) · JbdE329`. -/
theorem top_rowTE (c : G.Block) (T : Finset G.Block) (hT : ∀ e ∈ T, 12 ≤ G.blockDist c e) :
    ∑ e ∈ T, jwE329 c e * (epsB G 3 3.29e-4 e * valTE G tabQATE e) ≤ hBQTE * JbdE329 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsQ_eq]]
  exact rowsumG (lkTE tabQATE) (by norm_num) rowChecksQ c T hT

/-- **The top row sums at `κ = 3`** (exempt jumps): at most `ε_b QA(30, 30) · JFbdE329`. -/
theorem top_row_fullTE (c : G.Block) (T : Finset G.Block) :
    ∑ e ∈ T, jwE329 c e * (epsB G 3 3.29e-4 e * valTE G tabQATE e) ≤ hBQTE * JFbdE329 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsQ_eq]]
  exact rowsum_fullG (lkTE tabQATE) (by norm_num) rowChecksFQ c T

end S3Geom

end QECML
