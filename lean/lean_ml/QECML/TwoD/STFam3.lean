import QECML.TwoD.STFam2

/-!
# Stacked T2*: the before-mark move values

For packed walk and step-state tables `tw`, `tq` (one per value class) that pass the kernel's walk, step-state, root
and bound checks at every class (`KT`), with the untracked tables of `QECML.TwoD.STk.Tab`, the before-mark move values
of the tracked family automaton `famAutTG` (offsets `6 ≤ |v|∞ ≤ 10` for steps and leaves, `≤ 21` for links, mark
weight `wmarkG 12`):

* `RAC`: in the step states the tracked step-state lookup minus the mark (`Q - W · PA` in the box `|u|∞ ≤ 11`,
  `Qfar - W0 · PA` outside), in state `B` the root value `αB - W(0) · PB`, in the leaf state the link term `l1` of the
  step class;
* `RST`: `RAC`, except in state `B` away from the root, where the value is the move sum itself;
* `RAC_nonneg`: these values are nonnegative.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The before-mark move values in the step states, at the root in state `B`, and in the leaf state. -/
noncomputable def RAC (G : S3Geom) (tw tq : ℕ → ℕ) : St4 → G.Block → G.Block → ℝ
  | .C, _, cur => (STk.l1F (sixB G cur) : ℝ) / 1000000000000000000000000000000
  | .B, _, cur => (STk.abF (vixB G cur) : ℝ) / 1000000000000 - wmarkG 12 (WwST G tw) cur cur * valST G STk.pbF cur
  | _, r, cur => (wlN tq STk.qfF (disp r cur) (vixB G cur) : ℝ) / 1000000000000 -
      wmarkG 12 (WwST G tw) r cur * valST G STk.paF cur

/-- **The before-mark move values**: `RAC`, except in state `B` away from the root, where the value is the move sum
itself. -/
noncomputable def RST (G : S3Geom) (tw tq : ℕ → ℕ) (x : St4) (r cur : G.Block) : ℝ :=
  match x with
  | .B => if r = cur then RAC G tw tq .B r cur else
      ∑ m : G.Move, (if St4.allowed 6 10 21 .B cur m then
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur m * (wmarkG 12 (WwST G tw) (rootNext r m) m.blk *
          PST G (St4.next .B m) (nextBlk cur m) + RAC G tw tq (St4.next .B m) (rootNext r m) (nextBlk cur m)) else 0)
  | x => RAC G tw tq x r cur

/-- **The kernel's tracked checks**: walk, step-state, root and bound checks at every class. -/
structure KT (tw tq : ℕ → ℕ) : Prop where
  tw_ok : ∀ a, a < 61 → ∀ b, b < 61 → STk.chkTW tw STk.w0F STk.lxF a b = true
  tq_ok : ∀ a, a < 61 → ∀ b, b < 61 → STk.chkTQ tw tq STk.qfF STk.paF STk.l1F STk.tnPk a b = true
  ab_ok : ∀ a, a < 61 → ∀ b, b < 61 →
    STk.chkAB tw tq STk.qfF STk.pbF STk.pcF STk.abF STk.l1F STk.tnPk STk.n0Pk a b = true
  le_ok : ∀ c, c < 2601 → STk.chkLe tw tq STk.w0F STk.qfF c = true

variable {tw tq : ℕ → ℕ}

theorem KT.leW (h : KT tw tq) : ∀ c, c < 2601 → ∀ k, k < 529 → STk.lk (tw c) (k + 1) ≤ STk.w0F c :=
  fun c hc k hk => (STk.chkLe_spec (h.le_ok c hc) k hk).1

theorem KT.leQ (h : KT tw tq) : ∀ c, c < 2601 → ∀ k, k < 529 → STk.lk (tq c) (k + 1) ≤ STk.qfF c :=
  fun c hc k hk => (STk.chkLe_spec (h.le_ok c hc) k hk).2

/-- The mark weight is the walk table's tracked lookup. -/
theorem wmark_ST (hU : KU) (r b : G.Block) :
    wmarkG 12 (WwST G tw) r b = (wlN tw STk.w0F (disp r b) (vixB G b) : ℝ) / 1000000000000 :=
  flag_WwST hU tw _ b

/-- The step-state check at a block, displacement `u` in the box. -/
theorem ckTQ (h : KT tw tq) (cur : G.Block) {u : ℤ × ℤ} (hu : linf u ≤ 11) :
    1000000 * STk.lk (tw (vixB G cur)) ((u.1 + 11).toNat * 23 + (u.2 + 11).toNat + 1) * STk.paF (vixB G cur) +
      STk.sumQ tq STk.qfF STk.tnPk (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) (u.1 + 11).toNat
        (u.2 + 11).toNat + STk.l1F (sixB G cur) ≤
      1000000000000000000 * STk.lk (tq (vixB G cur)) ((u.1 + 11).toNat * 23 + (u.2 + 11).toNat + 1) := by
  have hu' : u.1.natAbs ≤ 11 ∧ u.2.natAbs ≤ 11 := by simpa only [linf, max_le_iff] using hu
  have hk := STk.chkTQ_spec (h.tq_ok (min cur.1.val 60) (by omega) (min (G.nx - 1 - cur.1.val) 60) (by omega))
    ((u.1 + 11).toNat) (by omega) ((u.2 + 11).toNat) (by omega)
  rw [vix_cc 60 (by norm_num), six_cc 60 (by norm_num)] at hk
  exact hk

/-- The root check at a block. -/
theorem ckAB (h : KT tw tq) (cur : G.Block) :
    1000000000000 * STk.lk (tw (vixB G cur)) 265 * STk.pbF (vixB G cur) +
      1000000 * STk.sumQ tq STk.qfF STk.tnPk (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) 11 11 +
      1000000 * STk.pcF (vixB G cur) *
        STk.sumW tw (fun _ => 0) (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) 11 11 +
      STk.l1F (sixB G cur) * STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) ≤
      1000000000000000000000000 * STk.abF (vixB G cur) := by
  have hk := STk.chkAB_spec (h.ab_ok (min cur.1.val 60) (by omega) (min (G.nx - 1 - cur.1.val) 60) (by omega))
  rw [vix_cc 60 (by norm_num), six_cc 60 (by norm_num)] at hk
  exact hk

/-- The walk table at the root of its own displacement. -/
theorem wlN_root (b : G.Block) : wlN tw STk.w0F (disp b b) (vixB G b) = STk.lk (tw (vixB G b)) 265 := by
  rw [disp_self]
  unfold wlN
  rw [ite_eq_left (by decide)]
  rfl

theorem RAC_nonneg (hU : KU) (h : KT tw tq) (x : St4) (r cur : G.Block) : 0 ≤ RAC G tw tq x r cur := by
  cases x with
  | C => exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  | B =>
    show 0 ≤ (STk.abF (vixB G cur) : ℝ) / 1000000000000 - wmarkG 12 (WwST G tw) cur cur * valST G STk.pbF cur
    rw [wmark_ST hU, wlN_root]
    have hk := nat_le_real_ST (ckAB h cur)
    push_cast at hk
    unfold valST
    have hq : (0 : ℝ) ≤ (STk.sumQ tq STk.qfF STk.tnPk (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) 11 11 : ℝ) :=
      Nat.cast_nonneg _
    have hw : (0 : ℝ) ≤ (STk.pcF (vixB G cur) : ℝ) *
        (STk.sumW tw (fun _ => 0) (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) 11 11 : ℝ) := by positivity
    have hl : (0 : ℝ) ≤ (STk.l1F (sixB G cur) : ℝ) *
        (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60) : ℝ) := by positivity
    nlinarith
  | A1 | A2 =>
    show 0 ≤ (wlN tq STk.qfF (disp r cur) (vixB G cur) : ℝ) / 1000000000000 -
      wmarkG 12 (WwST G tw) r cur * valST G STk.paF cur
    rw [wmark_ST hU]
    unfold valST wlN
    by_cases hu : linf (disp r cur) ≤ 11
    · rw [ite_eq_left hu, ite_eq_left hu]
      have hk := nat_le_real_ST (ckTQ h cur hu)
      push_cast at hk
      unfold bix
      have h1 : (0 : ℝ) ≤ (STk.sumQ tq STk.qfF STk.tnPk (min cur.1.val 60) (min (G.nx - 1 - cur.1.val) 60)
          ((disp r cur).1 + 11).toNat ((disp r cur).2 + 11).toNat : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (STk.l1F (sixB G cur) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · rw [ite_eq_right hu, ite_eq_right hu]
      obtain ⟨-, -, -, -, -, -, -, -, hq, -, -⟩ := ckU hU cur
      have hk := nat_le_real_ST hq
      push_cast at hk
      have h1 : (0 : ℝ) ≤ (STk.sumC 10 STk.t0Pk STk.qfF (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) :=
        Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (STk.l1F (sixB G cur) : ℝ) := Nat.cast_nonneg _
      nlinarith

end S3Geom

end QECML
