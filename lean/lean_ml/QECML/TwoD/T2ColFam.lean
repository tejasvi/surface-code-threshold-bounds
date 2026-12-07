import QECML.TwoD.T2ColChkA
import QECML.TwoD.T2ColChkB
import QECML.TwoD.T2TransferE329

/-!
# Type-dependent levels: the family bound at `κ = 3`

Every code with `D = 6`: the class tables of `QECML.TwoD.T2ColTab` satisfy the one-move inequalities of the per-block
automata of `QECML.TwoD.T2Col` at every block (`colred_N`, `colred_T` reduce a one-move sum to the kernel's sum at the
check class of the current column), so the family keys from a root `r0` weigh at most
`FcTE G r0 = W2 (r0) · PB (r0) + RB (r0)` (values at the class of the root's column), each counted block at its own
level (`3 ε_b` in the three columns at each side, `ε_b = 3.29e-4` in the bulk).

* `FamBCol G εf Fc`: the family keys from any root `r0` weigh at most `Fc r0`, with the per-block levels `εf`.
* `famBCol_of`: `FamBCol` from the witness and family factors of `T2Col` (the encoding of `fam_boundG`).
* `exc_TE`, `walk_TE`, `post_TE`, `pre_TE`: the one-move inequalities of the tables at every block.
* `famBCol_TE`: `FamBCol G (epsB G 3 3.29e-4) (FcTE G)` on every code with `D = 6`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-! ### The family bound in key form, per block -/

/-- **The family bound with per-block levels**: for every root, the family keys from it weigh at most `Fc r0`
(each counted block but the root at its level `εf`; without the root's level and the jump). -/
def FamBCol (G : S3Geom) (εf : G.Block → ℝ) (Fc : G.Block → ℝ) : Prop :=
  ∀ (r0 : G.Block) (K : Finset (G.Block × List G.Block × G.Block)), (∀ k ∈ K, KeyOKE329 r0 k) →
    ∑ k ∈ K, (k.2.1.tail.map εf).prod *
      Real.exp (0.0315 * (bl1 r0 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (r0.2.val : ℝ))) ≤ Fc r0

/-- `FamBCol` from the witness factors `Wc` and the family factor `Fc` (the encoding of `fam_boundG`). -/
theorem famBCol_of (hD : G.D = 6) {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) (Wc : ℕ → G.Block → ℝ)
    (hWc0 : ∀ c b, 0 ≤ Wc c b)
    (hwit : ∀ (x : St4) (N : ℕ) (cur : G.Block),
      (witAutG (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin x) εf).V N (.inl 0) cur ≤ Wc (cmin x) cur)
    (Fc : G.Block → ℝ)
    (hfam : ∀ (r0 : G.Block) (N : ℕ), (famAutG (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG εf 0.0315 0.015)
      (fun x mb => Wc (cmin x) mb)).V N (.B, false, r0) r0 ≤ Fc r0) :
    FamBCol G εf Fc := by
  intro r0 K hK
  classical
  let P : G.CRoute × G.Wit → Prop := fun f => f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
    f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1
  let dflt : G.CRoute × G.Wit := (⟨0, fun _ => r0, fun _ => [], fun _ => none⟩, .on 0 r0 [])
  let pick : G.Block × List G.Block × G.Block → G.CRoute × G.Wit :=
    fun k => if h : ∃ f, famKey f = k ∧ P f then Classical.choose h else dflt
  have hpick : ∀ k ∈ K, famKey (pick k) = k ∧ P (pick k) := by
    intro k hk
    obtain ⟨f, h1, h2, h3, h4⟩ := hK k hk
    have h : ∃ f, famKey f = k ∧ P f := ⟨f, h1, h2, h3, h4⟩
    have hp : pick k = Classical.choose h := dite_eq_left h
    rw [hp]
    exact Classical.choose_spec h
  have hinjK : Set.InjOn pick (K : Set _) := fun k hk k' hk' h => by
    rw [← (hpick k hk).1, ← (hpick k' hk').1, h]
  have hSw : G.D - 1 + 5 < 16 + 2 - G.D := by omega
  have hF := fam_boundG (a0 := 5) (a1 := 16) hε (μ := 0.0315) (s := 0.015) (by norm_num) hSw Wc hWc0 hwit r0
    (hfam r0) (K.image pick)
    (fun f hf => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hf
      exact (hpick k hk).2)
    (fun f hf f' hf' h => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf')
      have hkey : famKey (pick k) = famKey (pick k') := congrArg (fun e => (e.1, e.2.1, e.2.2.1)) h
      rw [(hpick k hk).1, (hpick k' hk').1] at hkey
      rw [hkey])
  rw [Finset.sum_image hinjK] at hF
  refine le_of_eq_of_le (Finset.sum_congr rfl fun k hk => ?_) hF
  have key : ∀ f : G.CRoute × G.Wit, ((famKey f).2.1.tail.map εf).prod *
      Real.exp (0.0315 * (bl1 r0 (famKey f).2.2 : ℝ) + 0.015 * (((famKey f).2.2.2.val : ℝ) - (r0.2.val : ℝ))) =
      ((f.1.blocks ++ f.2.blocks).tail.map εf).prod *
        Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) := fun f => rfl
  rw [← key (pick k), (hpick k hk).1]

/-! ### One-move sums at the check class -/

/-- The value of a class table at a block (`· 10⁻¹⁵`). -/
noncomputable def valTE (G : S3Geom) (tab : ℕ) (b : G.Block) : ℝ :=
  (lkTE tab (clsTE G.nx b.1.val) : ℝ) / 1000000000000000

theorem valTE_nonneg (tab : ℕ) (b : G.Block) : 0 ≤ valTE G tab b := by
  unfold valTE
  positivity

theorem valTE_cur (tab : ℕ) (cur : G.Block) :
    valTE G tab cur = (lkTE tab (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51)) : ℝ) / 1000000000000000 := by
  unfold valTE
  rw [clsTE_check]

theorem epsB3_nonneg (b : G.Block) : 0 ≤ epsB G 3 3.29e-4 b := epsC_nonneg (by norm_num) (by norm_num) _

theorem wbd_nonneg (v : ℤ × ℤ) : (0 : ℝ) ≤ ((WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ) :=
  Rat.cast_nonneg.2 (mul_nonneg (pow_nonneg (by norm_num [muUpE329]) _) (by
    unfold HbdE329
    split_ifs
    · exact pow_nonneg (by norm_num [sUpE329]) _
    · exact pow_nonneg (by norm_num [sInvE329]) _))

/-- **Untilted column reduction**: `Σ_{6 ≤ |b - cur|∞ ≤ A} εf(b) · v(class b)` is at most the kernel's sum at the
check class of `cur`, `· 10⁻⁶`. -/
theorem colred_N {A : ℕ} (hA : A ≤ 21) (cfN : ℕ)
    (hcf : ∀ j : ℕ, j < 2 * A + 1 → ((offBox 6 A).filter (fun v => v.1 = (j : ℤ) - A)).card = lkTE cfN j)
    (v : ℕ → ℕ) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A),
      epsB G 3 3.29e-4 b * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE A cfN v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) (2 * A + 1) : ℝ) / 1000000 := by
  have h := sum_offsets_col (G := G) 6 A (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun z => epsC G.nx 3 3.29e-4 z * (v (clsTE G.nx z.toNat) : ℝ))
    (fun z => mul_nonneg (epsC_nonneg (by norm_num) (by norm_num) z) (Nat.cast_nonneg _)) cur
  have hb := bridgeTE hA cfN (c := colSum 6 A (fun _ => (1 : ℝ))) (Qc := 1) one_pos (fun j hj => by
      rw [div_one]
      unfold colSum
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcf j hj]) v cur.1.isLt
  refine le_trans (le_of_eq ?_) (h.trans (hb.trans (le_of_eq (by ring))))
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Int.toNat_natCast, one_mul]
  rfl

/-- **Tilted column reduction**: for weights `g b ≤ εf(b) · Wbd(b - cur)`, `Σ_{6 ≤ |b - cur|∞ ≤ A} g b · v(class b)` is
at most the kernel's sum at the check class of `cur`, `· 10⁻¹⁸`. -/
theorem colred_T {A : ℕ} (hA : A ≤ 21) (cfT : ℕ)
    (hcf : ∀ j : ℕ, j < 2 * A + 1 → ∑ v ∈ (offBox 6 A).filter (fun v => v.1 = (j : ℤ) - A),
      WbdE329 (v.1.natAbs + v.2.natAbs) v.2 ≤ (lkTE cfT j : ℚ) / 1000000000000)
    (cur : G.Block) (g : G.Block → ℝ)
    (hg : ∀ b, g b ≤ epsB G 3 3.29e-4 b *
      ((WbdE329 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ))
    (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), g b * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE A cfT v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) (2 * A + 1) : ℝ) /
      (1000000000000 * 1000000) := by
  have h := sum_offsets_col (G := G) 6 A (fun v => ((WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ)) wbd_nonneg
    (fun z => epsC G.nx 3 3.29e-4 z * (v (clsTE G.nx z.toNat) : ℝ))
    (fun z => mul_nonneg (epsC_nonneg (by norm_num) (by norm_num) z) (Nat.cast_nonneg _)) cur
  have hb := bridgeTE hA cfT (c := colSum 6 A (fun v => ((WbdE329 (v.1.natAbs + v.2.natAbs) v.2 : ℚ) : ℝ)))
    (Qc := 1000000000000) (by norm_num) (fun j hj => by
      have hcast := Rat.cast_le (K := ℝ).2 (hcf j hj)
      push_cast at hcast
      unfold colSum
      exact hcast) v cur.1.isLt
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (h.trans hb)
  have hv : (0 : ℝ) ≤ (v (clsTE G.nx b.1.val) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (hg b) hv
  simp only [Int.toNat_natCast]
  calc g b * (v (clsTE G.nx b.1.val) : ℝ)
      ≤ epsB G 3 3.29e-4 b * ((WbdE329 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) *
          (v (clsTE G.nx b.1.val) : ℝ) := this
    _ = _ := by
        unfold epsB
        ring

/-- The per-block T2 weight of a step or link is at most the level times the rational tilt bound. -/
theorem t2gG_step_le (cur b : G.Block) :
    t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) ≤ epsB G 3 3.29e-4 b *
      ((WbdE329 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (t2g_step_leE329 cur b) (epsB3_nonneg b)

theorem t2gG_link_le (cur b : G.Block) :
    t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) ≤ epsB G 3 3.29e-4 b *
      ((WbdE329 ((disp cur b).1.natAbs + (disp cur b).2.natAbs) (disp cur b).2 : ℚ) : ℝ) :=
  mul_le_mul_of_nonneg_left (t2g_step_leE329 cur b) (epsB3_nonneg b)

/-! ### Grammar moves by kind -/

theorem sum_ite_filterTE (P Q : G.Block → Prop) [DecidablePred Q] (h : ∀ b, P b ↔ Q b) (f : G.Block → ℝ) :
    ∑ b, (if P b then f b else 0) = ∑ b ∈ univ.filter Q, f b := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : P b
  · rw [ite_eq_left hb, ite_eq_left ((h b).1 hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h' => hb ((h b).2 h'))]

theorem sum_ite_falseTE (P : G.Block → Prop) (h : ∀ b, ¬ P b) (f : G.Block → ℝ) :
    ∑ b, (if P b then f b else 0) = 0 :=
  Finset.sum_eq_zero fun b _ => ite_eq_right (h b)

theorem st4_split_B (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) :
    ∑ m : G.Move, (if St4.allowed D A0 A1 .B cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.step b) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.leaf b) := by
  rw [sum_move (fun m => if St4.allowed D A0 A1 .B cur m then F m else 0)]
  rw [sum_ite_filterTE (fun b => St4.allowed D A0 A1 .B cur (.step b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl),
    sum_ite_falseTE (fun b => St4.allowed D A0 A1 .B cur (.link b)) (fun b h => h),
    sum_ite_filterTE (fun b => St4.allowed D A0 A1 .B cur (.leaf b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl), add_zero]

theorem st4_split_A (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) (x : St4) (hx : x = .A1 ∨ x = .A2) :
    ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), F (.step b) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), F (.link b) := by
  rw [sum_move (fun m => if St4.allowed D A0 A1 x cur m then F m else 0)]
  rcases hx with rfl | rfl
  · rw [sum_ite_filterTE (fun b => St4.allowed D A0 A1 .A1 cur (.step b))
        (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl),
      sum_ite_filterTE (fun b => St4.allowed D A0 A1 .A1 cur (.link b))
        (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) (fun b => Iff.rfl),
      sum_ite_falseTE (fun b => St4.allowed D A0 A1 .A1 cur (.leaf b)) (fun b h => h), add_zero]
  · rw [sum_ite_filterTE (fun b => St4.allowed D A0 A1 .A2 cur (.step b))
        (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) (fun b => Iff.rfl),
      sum_ite_filterTE (fun b => St4.allowed D A0 A1 .A2 cur (.link b))
        (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) (fun b => Iff.rfl),
      sum_ite_falseTE (fun b => St4.allowed D A0 A1 .A2 cur (.leaf b)) (fun b h => h), add_zero]

theorem st4_split_C (D A0 A1 : ℕ) (F : G.Move → ℝ) (cur : G.Block) :
    ∑ m : G.Move, (if St4.allowed D A0 A1 .C cur m then F m else 0) =
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), F (.link b) := by
  rw [sum_move (fun m => if St4.allowed D A0 A1 .C cur m then F m else 0)]
  rw [sum_ite_falseTE (fun b => St4.allowed D A0 A1 .C cur (.step b)) (fun b h => h),
    sum_ite_filterTE (fun b => St4.allowed D A0 A1 .C cur (.link b))
      (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) (fun b => Iff.rfl),
    sum_ite_falseTE (fun b => St4.allowed D A0 A1 .C cur (.leaf b)) (fun b h => h), zero_add, add_zero]

/-! ### The one-move inequalities of the tables at every block -/

/-- Excursion tables by grammar state. -/
def tabXTE : St4 → ℕ
  | .B => tabXBTE
  | .A1 => tabXA1TE
  | .A2 => tabXA2TE
  | .C => tabXCTE

/-- Witness walk tables by the number of steps still needed (`0`, `1`, `≥ 2`). -/
def tabWTE : ℕ → ℕ
  | 0 => tabW0TE
  | 1 => tabW1TE
  | _ => tabW2TE

/-- After-mark tables by grammar state. -/
def tabPTE : St4 → ℕ
  | .B => tabPBTE
  | .A1 => tabPATE
  | .A2 => tabPATE
  | .C => tabPCTE

/-- Before-mark move tables by grammar state. -/
def tabRTE : St4 → ℕ
  | .B => tabRBTE
  | .A1 => tabRATE
  | .A2 => tabRATE
  | .C => tabRCTE

theorem sum_valTE (S : Finset G.Block) (g : G.Block → ℝ) (tab : ℕ) :
    ∑ b ∈ S, g b * valTE G tab b = (∑ b ∈ S, g b * (lkTE tab (clsTE G.nx b.1.val) : ℝ)) / 1000000000000000 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold valTE
  ring

/-- The before-mark successor values in natural numbers (`· 10⁻³⁰`). -/
theorem succ_valTE (tw tp tr : ℕ) (b : G.Block) :
    valTE G tw b * valTE G tp b + valTE G tr b =
      ((lkTE tw (clsTE G.nx b.1.val) * lkTE tp (clsTE G.nx b.1.val) +
        1000000000000000 * lkTE tr (clsTE G.nx b.1.val) : ℕ) : ℝ) / 1000000000000000000000000000000 := by
  unfold valTE
  push_cast
  ring

/-- The untilted one-move sums at the check class (`S0`, `S1`) and the leaf level sum. -/
theorem red_N0 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      epsB G 3 3.29e-4 b * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 10 cfN0TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 21 : ℝ) / 1000000 :=
  colred_N (A := 10) (by norm_num) cfN0TE cfN0_TE v cur

theorem red_N1 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      epsB G 3 3.29e-4 b * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 21 cfN1TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 43 : ℝ) / 1000000 :=
  colred_N (A := 21) (by norm_num) cfN1TE cfN1_TE v cur

theorem red_L0 (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G 3 3.29e-4 b ≤
    (sumLpTE 10 cfN0TE (fun _ => 1) (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 21 : ℝ) / 1000000 := by
  have h := red_N0 cur (fun _ => 1)
  simp only [Nat.cast_one, mul_one] at h
  exact h

theorem red_T0 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 10 cfT0TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 21 : ℝ) / (1000000000000 * 1000000) :=
  colred_T (A := 10) (by norm_num) cfT0TE cfT0_TE cur _ (t2gG_step_le cur) v

theorem red_T1 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 21 cfT1TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 43 : ℝ) / (1000000000000 * 1000000) :=
  colred_T (A := 21) (by norm_num) cfT1TE cfT1_TE cur _ (t2gG_link_le cur) v

theorem nat_le_real {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 h

theorem ck_lt (cur : G.Block) : min cur.1.val 51 < 52 ∧ min (G.nx - 1 - cur.1.val) 51 < 52 := by omega

/-- **The excursion tables** satisfy the Bellman inequalities of `witAutG`'s excursion states at every block. -/
theorem exc_TE (hD : G.D = 6) (x : St4) (cur : G.Block) :
    (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
        epsB G 3 3.29e-4 m.blk * valTE G (tabXTE (St4.next x m)) (nextBlk cur m) else 0) ≤
    valTE G (tabXTE x) cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases x with
  | B =>
    rw [st4_split_B]
    show (if St4.B = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabXA1TE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabXCTE cur) ≤ valTE G tabXBTE cur
    rw [ite_eq_right (by decide), zero_add, sum_valTE, ← Finset.sum_mul, valTE_cur, valTE_cur]
    have h1 := red_N0 cur (lkTE tabXA1TE)
    have h2 := red_L0 cur
    have hc := nat_le_real (chkXBTE _ ha _ hb)
    push_cast at hc
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (lkTE tabXCTE
      (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51))) : (0 : ℝ) ≤ _)
    nlinarith
  | A1 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inl rfl)]
    show (if St4.A1 = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabXA2TE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G 3 3.29e-4 b * valTE G tabXBTE b) ≤ valTE G tabXA1TE cur
    rw [ite_eq_right (by decide), zero_add, sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_N0 cur (lkTE tabXA2TE)
    have h2 := red_N1 cur (lkTE tabXBTE)
    have hc := nat_le_real (chkXA1TE _ ha _ hb)
    push_cast at hc
    linarith
  | A2 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inr rfl)]
    show (if St4.A2 = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabXA2TE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G 3 3.29e-4 b * valTE G tabXBTE b) ≤ valTE G tabXA2TE cur
    rw [ite_eq_left rfl, sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_N0 cur (lkTE tabXA2TE)
    have h2 := red_N1 cur (lkTE tabXBTE)
    have hc := nat_le_real (chkXA2TE _ ha _ hb)
    push_cast at hc
    linarith
  | C =>
    rw [st4_split_C]
    show (if St4.C = St4.A2 then (1 : ℝ) else 0) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G 3 3.29e-4 b * valTE G tabXBTE b ≤ valTE G tabXCTE cur
    rw [ite_eq_right (by decide), zero_add, sum_valTE, valTE_cur]
    have h2 := red_N1 cur (lkTE tabXBTE)
    have hc := nat_le_real (chkXCTE _ ha _ hb)
    push_cast at hc
    linarith

/-- **The witness walk tables** satisfy the Bellman inequalities of `witAutG`'s walk states (at least `c ≤ 2` steps)
at every block. -/
theorem walk_TE (hD : G.D = 6) (c : ℕ) (hc2 : c ≤ 2) (k : ℕ) (cur : G.Block) :
    (if c ≤ k then (1 : ℝ) else 0) +
      ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
        epsB G 3 3.29e-4 b * valTE G (tabWTE (c - min (k + 1) c)) b +
      ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
        epsB G 3 3.29e-4 b * valTE G (tabXTE .B) b ≤ valTE G (tabWTE (c - k)) cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  have h2 := red_N1 cur (lkTE tabXBTE)
  by_cases hck : c ≤ k
  · rw [ite_eq_left hck, show c - min (k + 1) c = 0 by omega, show c - k = 0 by omega]
    show 1 + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabW0TE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G 3 3.29e-4 b * valTE G tabXBTE b ≤ valTE G tabW0TE cur
    rw [sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_N0 cur (lkTE tabW0TE)
    have hc := nat_le_real (chkW0TE _ ha _ hb)
    push_cast at hc
    linarith
  · rw [ite_eq_right hck, zero_add]
    rcases (by omega : (c - k = 1 ∧ c - min (k + 1) c = 0) ∨ (c - k = 2 ∧ c - min (k + 1) c = 1)) with
      ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          epsB G 3 3.29e-4 b * valTE G tabW0TE b +
        ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
          epsB G 3 3.29e-4 b * valTE G tabXBTE b ≤ valTE G tabW1TE cur
      rw [sum_valTE, sum_valTE, valTE_cur]
      have h1 := red_N0 cur (lkTE tabW0TE)
      have hc := nat_le_real (chkW1TE _ ha _ hb)
      push_cast at hc
      linarith
    · rw [e1, e2]
      show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          epsB G 3 3.29e-4 b * valTE G tabW1TE b +
        ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
          epsB G 3 3.29e-4 b * valTE G tabXBTE b ≤ valTE G tabW2TE cur
      rw [sum_valTE, sum_valTE, valTE_cur]
      have h1 := red_N0 cur (lkTE tabW1TE)
      have hc := nat_le_real (chkW2TE _ ha _ hb)
      push_cast at hc
      linarith

/-- **The after-mark tables** satisfy the one-move inequalities of `famAutG` after the mark at every block. -/
theorem post_TE (hD : G.D = 6) (x : St4) (cur : G.Block) :
    (if x = .B then (0 : ℝ) else 1) +
      ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur m * valTE G (tabPTE (St4.next x m)) (nextBlk cur m) else 0) ≤
    valTE G (tabPTE x) cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases x with
  | B =>
    rw [st4_split_B]
    show (if St4.B = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabPATE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * valTE G tabPCTE cur) ≤ valTE G tabPBTE cur
    rw [ite_eq_left rfl, zero_add, sum_valTE, ← Finset.sum_mul, valTE_cur, valTE_cur]
    have h1 := red_T0 cur (lkTE tabPATE)
    have h2 := red_L0 cur
    have hc := nat_le_real (chkPBTE _ ha _ hb)
    push_cast at hc
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (lkTE tabPCTE
      (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51))) : (0 : ℝ) ≤ _)
    nlinarith
  | A1 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inl rfl)]
    show (if St4.A1 = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabPATE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabPBTE b) ≤ valTE G tabPATE cur
    rw [ite_eq_right (by decide), sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_T0 cur (lkTE tabPATE)
    have h2 := red_T1 cur (lkTE tabPBTE)
    have hc := nat_le_real (chkPATE _ ha _ hb)
    push_cast at hc
    linarith
  | A2 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inr rfl)]
    show (if St4.A2 = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * valTE G tabPATE b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabPBTE b) ≤ valTE G tabPATE cur
    rw [ite_eq_right (by decide), sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_T0 cur (lkTE tabPATE)
    have h2 := red_T1 cur (lkTE tabPBTE)
    have hc := nat_le_real (chkPATE _ ha _ hb)
    push_cast at hc
    linarith
  | C =>
    rw [st4_split_C]
    show (if St4.C = St4.B then (0 : ℝ) else 1) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * valTE G tabPBTE b ≤ valTE G tabPCTE cur
    rw [ite_eq_right (by decide), sum_valTE, valTE_cur]
    have h2 := red_T1 cur (lkTE tabPBTE)
    have hc := nat_le_real (chkPCTE _ ha _ hb)
    push_cast at hc
    linarith

/-- **The before-mark tables** satisfy the one-move inequalities of `famAutG` before the mark at every block (mark
weights `W_{c_min}` at the block of the move). -/
theorem pre_TE (hD : G.D = 6) (x : St4) (cur : G.Block) :
    ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
      t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur m *
        (valTE G (tabWTE (cmin (St4.next x m))) m.blk * valTE G (tabPTE (St4.next x m)) (nextBlk cur m) +
          valTE G (tabRTE (St4.next x m)) (nextBlk cur m)) else 0) ≤
    valTE G (tabRTE x) cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases x with
  | B =>
    rw [st4_split_B]
    show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW1TE b * valTE G tabPATE b + valTE G tabRATE b) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * (valTE G tabW1TE b * valTE G tabPCTE cur + valTE G tabRCTE cur) ≤
      valTE G tabRBTE cur
    have hs1 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW1TE b * valTE G tabPATE b + valTE G tabRATE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * (rA1TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rA1TE
      ring
    have hs2 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G 3 3.29e-4 b * (valTE G tabW1TE b * valTE G tabPCTE cur + valTE G tabRCTE cur) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          epsB G 3 3.29e-4 b * valTE G tabW1TE b) * valTE G tabPCTE cur +
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G 3 3.29e-4 b) *
          valTE G tabRCTE cur := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hs1, hs2, sum_valTE, valTE_cur, valTE_cur, valTE_cur]
    have h1 := red_T0 cur rA1TE
    have h2 := red_N0 cur (lkTE tabW1TE)
    have h3 := red_L0 cur
    have hc := nat_le_real (chkRBTE _ ha _ hb)
    push_cast at hc
    have hPC : (0 : ℝ) ≤ (lkTE tabPCTE (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51)) : ℝ) :=
      Nat.cast_nonneg _
    have hRC : (0 : ℝ) ≤ (lkTE tabRCTE (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51)) : ℝ) :=
      Nat.cast_nonneg _
    have h2' := mul_le_mul_of_nonneg_right h2 hPC
    have h3' := mul_le_mul_of_nonneg_right h3 hRC
    nlinarith
  | A1 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inl rfl)]
    show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW0TE b * valTE G tabPATE b + valTE G tabRATE b) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) ≤ valTE G tabRATE cur
    have hs1 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW0TE b * valTE G tabPATE b + valTE G tabRATE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * (rA0TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rA0TE
      ring
    have hs2 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * (rB2TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rB2TE
      ring
    rw [hs1, hs2, valTE_cur]
    have h1 := red_T0 cur rA0TE
    have h2 := red_T1 cur rB2TE
    have hc := nat_le_real (chkRATE _ ha _ hb)
    push_cast at hc
    linarith
  | A2 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inr rfl)]
    show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW0TE b * valTE G tabPATE b + valTE G tabRATE b) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) ≤ valTE G tabRATE cur
    have hs1 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) *
          (valTE G tabW0TE b * valTE G tabPATE b + valTE G tabRATE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.step b) * (rA0TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rA0TE
      ring
    have hs2 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * (rB2TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rB2TE
      ring
    rw [hs1, hs2, valTE_cur]
    have h1 := red_T0 cur rA0TE
    have h2 := red_T1 cur rB2TE
    have hc := nat_le_real (chkRATE _ ha _ hb)
    push_cast at hc
    linarith
  | C =>
    rw [st4_split_C]
    show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) ≤ valTE G tabRCTE cur
    have hs2 : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) *
          (valTE G tabW2TE b * valTE G tabPBTE b + valTE G tabRBTE b) =
        (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
          t2gG (epsB G 3 3.29e-4) 0.0315 0.015 cur (.link b) * (rB2TE (clsTE G.nx b.1.val) : ℝ)) /
            1000000000000000000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [succ_valTE]
      unfold rB2TE
      ring
    rw [hs2, valTE_cur]
    have h2 := red_T1 cur rB2TE
    have hc := nat_le_real (chkRCTE _ ha _ hb)
    push_cast at hc
    linarith

/-! ### The family bound -/

/-- The family factor from a root at `κ = 3`: `W2 · PB + RB` at the class of the root's column. -/
noncomputable def FcTE (G : S3Geom) (r0 : G.Block) : ℝ :=
  valTE G tabW2TE r0 * valTE G tabPBTE r0 + valTE G tabRBTE r0

theorem cmin_le_two (x : St4) : cmin x ≤ 2 := by
  cases x <;> decide

/-- **The family bound at `κ = 3`** on every code with `D = 6`: the family keys from any root `r0` weigh at most
`FcTE G r0`, each counted block at its own level `epsB G 3 3.29e-4`. -/
theorem famBCol_TE (hD : G.D = 6) : FamBCol G (epsB G 3 3.29e-4) (FcTE G) := by
  refine famBCol_of hD epsB3_nonneg (fun c b => valTE G (tabWTE c) b) (fun c b => valTE_nonneg _ _)
    (fun x N cur => ?_) (FcTE G) (fun r0 N => ?_)
  · have h := witAutG_le (G := G) (D := G.D) (A0 := G.D - 1 + 5) (A1 := G.D - 1 + 16) (c := cmin x)
      epsB3_nonneg (fun k b => valTE G (tabWTE (cmin x - k)) b) (fun y b => valTE G (tabXTE y) b)
      (fun k b => valTE_nonneg _ _) (fun y b => valTE_nonneg _ _)
      (fun k cur => walk_TE hD (cmin x) (cmin_le_two x) k cur) (fun y cur => exc_TE hD y cur) N (.inl 0) cur
    exact h
  · have h := famAutG_le (G := G) (D := G.D) (A0 := G.D - 1 + 5) (A1 := G.D - 1 + 16)
      (tg := t2gG (epsB G 3 3.29e-4) 0.0315 0.015) (Mk := fun x mb => valTE G (tabWTE (cmin x)) mb)
      (t2gG_nonneg epsB3_nonneg _ _) (fun x b => valTE_nonneg _ _) (fun x b => valTE G (tabPTE x) b)
      (fun x b => valTE G (tabRTE x) b) (fun x b => valTE_nonneg _ _) (fun x b => valTE_nonneg _ _)
      (fun x cur => post_TE hD x cur) (fun x cur => pre_TE hD x cur) N (.B, false, r0) r0
    exact h

end S3Geom

end QECML
