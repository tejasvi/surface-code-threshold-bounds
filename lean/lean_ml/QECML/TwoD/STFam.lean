import QECML.TwoD.STBridge2

/-!
# Stacked T2*: the untracked tables at every block

The untracked tables of `QECML.TwoD.STk.Tab` at the value class of a block (`valST`, `· 10⁻¹²`): the excursion values
`exST` and the after-mark values `PST`. Given the kernel's untracked checks at every check class (`KU`, `chkU`), they
satisfy the Bellman inequalities of the excursion states of `witAutTG` (`exc_ST`) and of the after-mark states of
`famAutTG` (`post_ST`) at every block of every code with `D = 6`, each counted block at its own level
`epsB G (869/181) 3.62e-4`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- An untracked value table at the value class of a block, `· 10⁻¹²`. -/
noncomputable def valST (G : S3Geom) (t : ℕ → ℕ) (b : G.Block) : ℝ := (t (vixB G b) : ℝ) / 1000000000000

theorem valST_nonneg (t : ℕ → ℕ) (b : G.Block) : 0 ≤ valST G t b := by
  unfold valST
  positivity

theorem sum_valST (S : Finset G.Block) (g : G.Block → ℝ) (t : ℕ → ℕ) :
    ∑ b ∈ S, g b * valST G t b = (∑ b ∈ S, g b * (t (vixB G b) : ℝ)) / 1000000000000 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold valST
  ring

/-- The excursion values. -/
noncomputable def exST (G : S3Geom) : St4 → G.Block → ℝ
  | .B => valST G STk.xbF
  | .A1 => valST G STk.xa1F
  | .A2 => valST G STk.xa2F
  | .C => valST G STk.xcF

theorem exST_nonneg (x : St4) (b : G.Block) : 0 ≤ exST G x b := by
  cases x <;> exact valST_nonneg _ _

/-- The after-mark values (`PA` in both step states). -/
noncomputable def PST (G : S3Geom) : St4 → G.Block → ℝ
  | .B => valST G STk.pbF
  | .A1 => valST G STk.paF
  | .A2 => valST G STk.paF
  | .C => valST G STk.pcF

theorem PST_nonneg (x : St4) (b : G.Block) : 0 ≤ PST G x b := by
  cases x <;> exact valST_nonneg _ _

/-- **The kernel's untracked checks at every check class.** -/
def KU : Prop := ∀ a, a < 72 → ∀ b, b < 72 →
  STk.chkU STk.xbF STk.xa1F STk.xa2F STk.xcF STk.w0F STk.pbF STk.paF STk.pcF STk.qfF STk.abF STk.lxF STk.l1F STk.n0Pk
    STk.n1Pk STk.t0Pk STk.t1Pk a b = true

/-- The value class at the check class of a block is the block's value class. -/
theorem vix_cc (C : ℕ) (hC : 50 ≤ C) (cur : G.Block) :
    STk.vix (min cur.1.val C) (min (G.nx - 1 - cur.1.val) C) = vixB G cur := by
  unfold vixB
  rw [STk.vix_eq, STk.vix_eq]
  omega

/-- The step class at the check class of a block is the block's step class. -/
theorem six_cc (C : ℕ) (hC : 60 ≤ C) (cur : G.Block) :
    STk.six (min cur.1.val C) (min (G.nx - 1 - cur.1.val) C) = sixB G cur := by
  unfold sixB
  rw [STk.six_eq, STk.six_eq]
  omega

/-- The untracked checks at the check class of a block. -/
theorem ckU (hU : KU) (cur : G.Block) :
    let a := min cur.1.val 71
    let b := min (G.nx - 1 - cur.1.val) 71
    let o := vixB G cur
    STk.sumC 10 STk.n0Pk STk.xa1F a b + STk.sumC 10 STk.n0Pk (fun _ => 1) a b * STk.xcF o ≤ 1000000 * STk.xbF o ∧
    STk.sumC 10 STk.n0Pk STk.xa2F a b + STk.sumC 21 STk.n1Pk STk.xbF a b ≤ 1000000 * STk.xa1F o ∧
    1000000000000000000 + STk.sumC 10 STk.n0Pk STk.xa2F a b + STk.sumC 21 STk.n1Pk STk.xbF a b ≤
      1000000 * STk.xa2F o ∧
    STk.sumC 21 STk.n1Pk STk.xbF a b ≤ 1000000 * STk.xcF o ∧
    1000000000000000000 + STk.sumC 10 STk.n0Pk STk.w0F a b + STk.sumC 21 STk.n1Pk STk.xbF a b ≤
      1000000 * STk.w0F o ∧
    STk.sumC 10 STk.t0Pk STk.paF a b + 1000000000000 * STk.sumC 10 STk.n0Pk (fun _ => 1) a b * STk.pcF o ≤
      1000000000000000000 * STk.pbF o ∧
    1000000000000000000000000000000 + STk.sumC 10 STk.t0Pk STk.paF a b + STk.sumC 21 STk.t1Pk STk.pbF a b ≤
      1000000000000000000 * STk.paF o ∧
    1000000000000000000000000000000 + STk.sumC 21 STk.t1Pk STk.pbF a b ≤ 1000000000000000000 * STk.pcF o ∧
    1000000 * STk.w0F o * STk.paF o + STk.sumC 10 STk.t0Pk STk.qfF a b + STk.l1F (sixB G cur) ≤
      1000000000000000000 * STk.qfF o ∧
    STk.sumC 21 STk.n1Pk STk.xbF a b ≤ STk.lxF (sixB G cur) ∧
    STk.sumC 21 STk.t1Pk STk.abF a b ≤ STk.l1F (sixB G cur) := by
  have h := STk.chkU_spec (hU (min cur.1.val 71) (by omega) (min (G.nx - 1 - cur.1.val) 71) (by omega))
  rw [vix_cc 71 (by norm_num), six_cc 71 (by norm_num)] at h
  exact h

theorem nat_le_real_ST {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 h

/-- **The excursion tables** satisfy the Bellman inequalities of `witAutTG`'s excursion states at every block. -/
theorem exc_ST (hD : G.D = 6) (hU : KU) (x : St4) (cur : G.Block) :
    (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
        epsB G (869/181) 3.62e-4 m.blk * exST G (St4.next x m) (nextBlk cur m) else 0) ≤ exST G x cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨e1, e2, e3, e4, -, -, -, -, -, -, -⟩ := ckU hU cur
  have l0 := red_L0_ST cur
  cases x with
  | B =>
    rw [st4_split_B]
    show (if St4.B = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G STk.xa1F b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G STk.xcF cur) ≤ valST G STk.xbF cur
    rw [ite_eq_right (by decide), zero_add, sum_valST, ← Finset.sum_mul]
    have h1 := red_N0_ST cur STk.xa1F
    have hc := nat_le_real_ST e1
    push_cast at hc
    unfold valST
    calc (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
            epsB G (869/181) 3.62e-4 b * (STk.xa1F (vixB G b) : ℝ)) / 1000000000000 +
          (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b) *
            ((STk.xcF (vixB G cur) : ℝ) / 1000000000000)
        ≤ (STk.sumC 10 STk.n0Pk STk.xa1F (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 /
            1000000000000 +
          (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 *
            ((STk.xcF (vixB G cur) : ℝ) / 1000000000000) := by gcongr
      _ = ((STk.sumC 10 STk.n0Pk STk.xa1F (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) +
            (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) *
              (STk.xcF (vixB G cur) : ℝ)) / 1000000000000000000 := by ring
      _ ≤ (1000000 * (STk.xbF (vixB G cur) : ℝ)) / 1000000000000000000 := by gcongr
      _ = (STk.xbF (vixB G cur) : ℝ) / 1000000000000 := by ring
  | A1 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inl rfl)]
    show (if St4.A1 = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G STk.xa2F b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G (869/181) 3.62e-4 b * valST G STk.xbF b) ≤ valST G STk.xa1F cur
    rw [ite_eq_right (by decide), zero_add, sum_valST, sum_valST]
    have h1 := red_N0_ST cur STk.xa2F
    have h2 := red_N1_ST cur STk.xbF
    have hc := nat_le_real_ST e2
    push_cast at hc
    unfold valST
    linarith
  | A2 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inr rfl)]
    show (if St4.A2 = St4.A2 then (1 : ℝ) else 0) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G STk.xa2F b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G (869/181) 3.62e-4 b * valST G STk.xbF b) ≤ valST G STk.xa2F cur
    rw [ite_eq_left rfl, sum_valST, sum_valST]
    have h1 := red_N0_ST cur STk.xa2F
    have h2 := red_N1_ST cur STk.xbF
    have hc := nat_le_real_ST e3
    push_cast at hc
    unfold valST
    linarith
  | C =>
    rw [st4_split_C]
    show (if St4.C = St4.A2 then (1 : ℝ) else 0) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G (869/181) 3.62e-4 b * valST G STk.xbF b ≤ valST G STk.xcF cur
    rw [ite_eq_right (by decide), zero_add, sum_valST]
    have h2 := red_N1_ST cur STk.xbF
    have hc := nat_le_real_ST e4
    push_cast at hc
    unfold valST
    linarith

/-- **The after-mark tables** satisfy the one-move inequalities of `famAutTG` after the mark at every block. -/
theorem post_ST (hD : G.D = 6) (hU : KU) (x : St4) (cur : G.Block) :
    (if x = .B then (0 : ℝ) else 1) +
      ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur m * PST G (St4.next x m) (nextBlk cur m) else 0) ≤ PST G x cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨-, -, -, -, -, p1, p2, p3, -, -, -⟩ := ckU hU cur
  have l0 := red_L0_ST cur
  cases x with
  | B =>
    rw [st4_split_B]
    show (if St4.B = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G STk.paF b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.leaf b) * valST G STk.pcF cur) ≤ valST G STk.pbF cur
    rw [ite_eq_left rfl, zero_add, sum_valST, ← Finset.sum_mul]
    have hleaf : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.leaf b) =
        ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b := rfl
    rw [hleaf]
    have h1 := red_T0_ST cur STk.paF
    have hc := nat_le_real_ST p1
    push_cast at hc
    unfold valST
    calc (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
            t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * (STk.paF (vixB G b) : ℝ)) / 1000000000000 +
          (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b) *
            ((STk.pcF (vixB G cur) : ℝ) / 1000000000000)
        ≤ (STk.sumC 10 STk.t0Pk STk.paF (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) /
            (1000000000000 * 1000000) / 1000000000000 +
          (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 *
            ((STk.pcF (vixB G cur) : ℝ) / 1000000000000) := by gcongr
      _ = ((STk.sumC 10 STk.t0Pk STk.paF (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) +
            1000000000000 * (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) *
              (STk.pcF (vixB G cur) : ℝ)) / 1000000000000000000000000000000 := by ring
      _ ≤ (1000000000000000000 * (STk.pbF (vixB G cur) : ℝ)) / 1000000000000000000000000000000 := by gcongr
      _ = (STk.pbF (vixB G cur) : ℝ) / 1000000000000 := by ring
  | A1 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inl rfl)]
    show (if St4.A1 = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G STk.paF b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G STk.pbF b) ≤ valST G STk.paF cur
    rw [ite_eq_right (by decide), sum_valST, sum_valST]
    have h1 := red_T0_ST cur STk.paF
    have h2 := red_T1_ST cur STk.pbF
    have hc := nat_le_real_ST p2
    push_cast at hc
    unfold valST
    linarith
  | A2 =>
    rw [st4_split_A _ _ _ _ _ _ (Or.inr rfl)]
    show (if St4.A2 = St4.B then (0 : ℝ) else 1) +
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G STk.paF b +
       ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G STk.pbF b) ≤ valST G STk.paF cur
    rw [ite_eq_right (by decide), sum_valST, sum_valST]
    have h1 := red_T0_ST cur STk.paF
    have h2 := red_T1_ST cur STk.pbF
    have hc := nat_le_real_ST p2
    push_cast at hc
    unfold valST
    linarith
  | C =>
    rw [st4_split_C]
    show (if St4.C = St4.B then (0 : ℝ) else 1) +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G STk.pbF b ≤ valST G STk.pcF cur
    rw [ite_eq_right (by decide), sum_valST]
    have h2 := red_T1_ST cur STk.pbF
    have hc := nat_le_real_ST p3
    push_cast at hc
    unfold valST
    linarith

end S3Geom

end QECML
