import QECML.TwoD.STFam3

/-!
# Stacked T2*: the one-move inequalities before the mark

The before-mark move values `RST` satisfy the one-move inequalities of `famAutTG` (offsets `6 ≤ |v|∞ ≤ 10` for steps
and leaves, `≤ 21` for links, mark weight `wmarkG 12`) at every root, block and state (`pre_ST`): a link reaches a new
root, where the value is `αB` (`link_val`, `link_ST`); in the step states the steps reach the tracked step-state
lookups (`pre_A`); at the root in state `B` the steps and the leaves are bounded by the root check; in state `B` away
from the root the value is the move sum itself.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom} {tw tq : ℕ → ℕ}

/-- A link reaches a new root: the mark at the root and the root value give `αB` there. -/
theorem link_val (b : G.Block) :
    wmarkG 12 (WwST G tw) b b * PST G .B b + RST G tw tq .B b b = (STk.abF (vixB G b) : ℝ) / 1000000000000 := by
  show wmarkG 12 (WwST G tw) b b * valST G STk.pbF b + (if b = b then RAC G tw tq .B b b else _) = _
  rw [ite_eq_left rfl]
  show _ + ((STk.abF (vixB G b) : ℝ) / 1000000000000 - wmarkG 12 (WwST G tw) b b * valST G STk.pbF b) = _
  ring

/-- **The links** from any block weigh at most the family link term of its step class. -/
theorem link_ST (hU : KU) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) *
        (wmarkG 12 (WwST G tw) b b * PST G .B b + RST G tw tq .B b b) ≤
      (STk.l1F (sixB G cur) : ℝ) / 1000000000000000000000000000000 := by
  simp only [link_val]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hl1⟩ := ckU hU cur
  have hk := nat_le_real_ST hl1
  have h := red_T1_ST cur STk.abF
  have hr : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * ((STk.abF (vixB G b) : ℝ) / 1000000000000) =
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * (STk.abF (vixB G b) : ℝ)) / 1000000000000 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [hr]
  linarith

theorem sumW_root (tw w0 w0' : ℕ → ℕ) (a b : ℕ) : STk.sumW tw w0 a b 11 11 = STk.sumW tw w0' a b 11 11 := by
  rw [STk.sumW_eq, STk.sumW_eq]
  refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
  have hp' := Finset.mem_range.1 hp
  have hq' := Finset.mem_range.1 hq
  have hb : (10 ≤ 11 + p ∧ 11 + p ≤ 32) ∧ (10 ≤ 11 + q ∧ 11 + q ≤ 32) := by omega
  rw [STk.tW_eq, STk.tW_eq]
  simp only [hb, and_self, ↓reduceIte]

/-- **The step states**: the before-mark values satisfy their one-move inequalities. -/
theorem pre_A (hU : KU) (h : KT tw tq) (x : St4) (hx : x = .A1 ∨ x = .A2) (r cur : G.Block) :
    ∑ m : G.Move, (if St4.allowed 6 10 21 x cur m then
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur m * (wmarkG 12 (WwST G tw) (rootNext r m) m.blk *
        PST G (St4.next x m) (nextBlk cur m) + RST G tw tq (St4.next x m) (rootNext r m) (nextBlk cur m)) else 0) ≤
    RST G tw tq x r cur := by
  rw [st4_split_A _ _ _ _ _ _ hx]
  have hRx : RST G tw tq x r cur = (wlN tq STk.qfF (disp r cur) (vixB G cur) : ℝ) / 1000000000000 -
      wmarkG 12 (WwST G tw) r cur * valST G STk.paF cur := by
    rcases hx with rfl | rfl <;> rfl
  have hS : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * (wmarkG 12 (WwST G tw) (rootNext r (.step b))
        (Move.step b).blk * PST G (St4.next x (.step b)) (nextBlk cur (.step b)) +
        RST G tw tq (St4.next x (.step b)) (rootNext r (.step b)) (nextBlk cur (.step b))) =
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) *
        ((wlN tq STk.qfF (disp r cur + disp cur b) (vixB G b) : ℝ) / 1000000000000) := by
    intro b _
    rw [← disp_trans]
    congr 1
    rcases hx with rfl | rfl <;>
    · show wmarkG 12 (WwST G tw) r b * valST G STk.paF b +
        ((wlN tq STk.qfF (disp r b) (vixB G b) : ℝ) / 1000000000000 -
          wmarkG 12 (WwST G tw) r b * valST G STk.paF b) = _
      ring
  have hL : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * (wmarkG 12 (WwST G tw) (rootNext r (.link b))
        (Move.link b).blk * PST G (St4.next x (.link b)) (nextBlk cur (.link b)) +
        RST G tw tq (St4.next x (.link b)) (rootNext r (.link b)) (nextBlk cur (.link b))) =
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) *
        (wmarkG 12 (WwST G tw) b b * PST G .B b + RST G tw tq .B b b) := by
    intro b _
    rcases hx with rfl | rfl <;> rfl
  rw [Finset.sum_congr rfl hS, Finset.sum_congr rfl hL, hRx, wmark_ST hU]
  have hlk := link_ST (tw := tw) (tq := tq) hU cur
  unfold valST
  by_cases hu : linf (disp r cur) ≤ 11
  · have hs := tilt_steps tq STk.qfF hu cur
    have hk := nat_le_real_ST (ckTQ h cur hu)
    push_cast at hk
    have hq : wlN tq STk.qfF (disp r cur) (vixB G cur) =
        STk.lk (tq (vixB G cur)) (((disp r cur).1 + 11).toNat * 23 + ((disp r cur).2 + 11).toNat + 1) := by
      unfold wlN bix
      rw [ite_eq_left hu]
    have hw : wlN tw STk.w0F (disp r cur) (vixB G cur) =
        STk.lk (tw (vixB G cur)) (((disp r cur).1 + 11).toNat * 23 + ((disp r cur).2 + 11).toNat + 1) := by
      unfold wlN bix
      rw [ite_eq_left hu]
    rw [hq, hw]
    nlinarith
  · have hstep : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) *
          ((wlN tq STk.qfF (disp r cur + disp cur b) (vixB G b) : ℝ) / 1000000000000) ≤
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * (STk.qfF (vixB G b) : ℝ) / 1000000000000 := by
      intro b _
      have h1 := wlN_le h.leQ (disp r cur + disp cur b) (vixB_lt b)
      have h1' : (wlN tq STk.qfF (disp r cur + disp cur b) (vixB G b) : ℝ) ≤ (STk.qfF (vixB G b) : ℝ) := by
        exact_mod_cast h1
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1' (by norm_num))
        (t2gG_nonneg epsB_ST_nonneg _ _ _ _)
    have hs2 := Finset.sum_le_sum hstep
    rw [← Finset.sum_div] at hs2
    have hT := red_T0_ST cur STk.qfF
    obtain ⟨-, -, -, -, -, -, -, -, hqf, -, -⟩ := ckU hU cur
    have hk := nat_le_real_ST hqf
    push_cast at hk
    have hq : wlN tq STk.qfF (disp r cur) (vixB G cur) = STk.qfF (vixB G cur) := by
      unfold wlN
      rw [ite_eq_right hu]
    have hw : wlN tw STk.w0F (disp r cur) (vixB G cur) = STk.w0F (vixB G cur) := by
      unfold wlN
      rw [ite_eq_right hu]
    rw [hq, hw]
    nlinarith

/-- **The before-mark move values** satisfy the one-move inequalities of `famAutTG` at every root, block and state. -/
theorem pre_ST (hU : KU) (h : KT tw tq) (x : St4) (r cur : G.Block) :
    ∑ m : G.Move, (if St4.allowed 6 10 21 x cur m then
      t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur m * (wmarkG 12 (WwST G tw) (rootNext r m) m.blk *
        PST G (St4.next x m) (nextBlk cur m) + RST G tw tq (St4.next x m) (rootNext r m) (nextBlk cur m)) else 0) ≤
    RST G tw tq x r cur := by
  cases x with
  | A1 => exact pre_A hU h .A1 (Or.inl rfl) r cur
  | A2 => exact pre_A hU h .A2 (Or.inr rfl) r cur
  | C =>
    rw [st4_split_C]
    exact link_ST hU cur
  | B =>
    by_cases hr : r = cur
    · subst hr
      rw [st4_split_B]
      show ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist r b ∧ G.blockDist r b ≤ 10),
          t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 r (.step b) *
            (wmarkG 12 (WwST G tw) r b * valST G STk.paF b +
              ((wlN tq STk.qfF (disp r b) (vixB G b) : ℝ) / 1000000000000 -
                wmarkG 12 (WwST G tw) r b * valST G STk.paF b)) +
        ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist r b ∧ G.blockDist r b ≤ 10),
          epsB G (869/181) 3.62e-4 b * (wmarkG 12 (WwST G tw) r b * valST G STk.pcF r +
            (STk.l1F (sixB G r) : ℝ) / 1000000000000000000000000000000) ≤
        (if r = r then RAC G tw tq .B r r else _)
      rw [ite_eq_left rfl]
      show _ ≤ (STk.abF (vixB G r) : ℝ) / 1000000000000 - wmarkG 12 (WwST G tw) r r * valST G STk.pbF r
      have hst : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist r b ∧ G.blockDist r b ≤ 10),
          t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 r (.step b) *
            (wmarkG 12 (WwST G tw) r b * valST G STk.paF b +
              ((wlN tq STk.qfF (disp r b) (vixB G b) : ℝ) / 1000000000000 -
                wmarkG 12 (WwST G tw) r b * valST G STk.paF b)) =
          t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 r (.step b) *
            ((wlN tq STk.qfF ((0 : ℤ × ℤ) + disp r b) (vixB G b) : ℝ) / 1000000000000) := by
        intro b _
        rw [zero_add]
        ring
      have hlf : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist r b ∧ G.blockDist r b ≤ 10),
          epsB G (869/181) 3.62e-4 b * (wmarkG 12 (WwST G tw) r b * valST G STk.pcF r +
            (STk.l1F (sixB G r) : ℝ) / 1000000000000000000000000000000) =
          valST G STk.pcF r * (epsB G (869/181) 3.62e-4 b *
            ((wlN tw STk.w0F ((0 : ℤ × ℤ) + disp r b) (vixB G b) : ℝ) / 1000000000000)) +
          (STk.l1F (sixB G r) : ℝ) / 1000000000000000000000000000000 * epsB G (869/181) 3.62e-4 b := by
        intro b _
        rw [wmark_ST hU, zero_add]
        ring
      rw [Finset.sum_congr rfl hst, Finset.sum_congr rfl hlf, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, wmark_ST hU, wlN_root]
      have hz : linf (0 : ℤ × ℤ) ≤ 11 := by decide
      have hs := tilt_steps tq STk.qfF hz r
      have hw := walk_steps tw STk.w0F hz r
      have h11 : ((0 : ℤ × ℤ).1 + 11).toNat = 11 := by decide
      have h11' : ((0 : ℤ × ℤ).2 + 11).toNat = 11 := by decide
      rw [h11, h11'] at hs hw
      rw [sumW_root tw STk.w0F (fun _ => 0)] at hw
      have hl0 := red_L0s_ST r
      have hk := nat_le_real_ST (ckAB h r)
      push_cast at hk
      have hpc : (0 : ℝ) ≤ valST G STk.pcF r := valST_nonneg _ _
      have hl1 : (0 : ℝ) ≤ (STk.l1F (sixB G r) : ℝ) / 1000000000000000000000000000000 := by positivity
      have e1 := mul_le_mul_of_nonneg_left hw hpc
      have e2 := mul_le_mul_of_nonneg_left hl0 hl1
      unfold valST at e1 hpc ⊢
      nlinarith
    · have hR : RST G tw tq .B r cur = ∑ m : G.Move, (if St4.allowed 6 10 21 .B cur m then
          t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur m * (wmarkG 12 (WwST G tw) (rootNext r m) m.blk *
            PST G (St4.next .B m) (nextBlk cur m) + RAC G tw tq (St4.next .B m) (rootNext r m) (nextBlk cur m))
          else 0) := by
        show (if r = cur then _ else _) = _
        rw [ite_eq_right hr]
      rw [hR]
      refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
      by_cases hm : St4.allowed 6 10 21 .B cur m
      · rw [ite_eq_left hm, ite_eq_left hm]
        cases m with
        | step b => rfl
        | leaf b => rfl
        | link b => exact (hm : False).elim
      · rw [ite_eq_right hm, ite_eq_right hm]

end S3Geom

end QECML
