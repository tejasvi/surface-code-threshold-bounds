import QECML.TwoD.STRow
import QECML.TwoD.STTabQ
import QECML.TwoD.STFam5
import QECML.TwoD.T2ColRoute
import QECML.TwoD.T2FinalT354

/-!
# Stacked T2*: route words, the top part and the family rows

* `route_noB_ST`: route words that may not end right after a link (the bottom routes), each move at the level of its
  block: at most the after-mark values `PA`, `PB`, `PC` of the class of the start column.
* `route_any_ST`: route words with any ending (the top routes): at most `QA`, `QB`, `QC`.
* `top_rowST`, `top_row_fullST`: a jump to a top root, the root's level and its any-ending route value sum to at most
  `ε_b QA(50, 50) · JbdT354` (resp. `JFbdT354`) on every code.
* `rowsum_ST`, `rowsum_fullST`: a jump to a landing root, the root's level and its family factor `FcST` sum to at most
  `h_B · JbdT354` (resp. `JFbdT354`), `h_B = ε_b αB(50, 50)`; with `e^{λ off}`, `r = 0.9071` and `r1 = 0.9592`
  (`r_ST`, `r1_ST`).
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The after-mark tables by route state. -/
def tabPGST : GState → ℕ → ℕ
  | .A => STk.paF
  | .B => STk.pbF
  | .C => STk.pcF

/-- The any-ending route tables by route state. -/
def tabQGST : GState → ℕ → ℕ
  | .A => qaF
  | .B => qbF
  | .C => qcF

/-- **Bottom route words**: route words that may not end right after a link, each move at the level of its block, sum
to at most the after-mark value of the class of the start column. -/
theorem route_noB_ST (hD : G.D = 6) (hU : KU) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015)
      (fun X => match X with | .A => 1 | .B => 0 | .C => 1) N X cur ≤ valST G (tabPGST X) cur := by
  refine GWsumE_le_blk (t2gG_nonneg epsB_ST_nonneg _ _) (fun X b => valST G (tabPGST X) b)
    (fun X b => valST_nonneg _ _) (fun X cur => ?_) N X cur
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨-, -, -, -, -, p1, p2, p3, -, -, -⟩ := ckU hU cur
  cases X with
  | A =>
    rw [gst_split_A]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G STk.paF b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G STk.pbF b) ≤ valST G STk.paF cur
    rw [sum_valST, sum_valST]
    have h1 := red_T0_ST cur STk.paF
    have h2 := red_T1_ST cur STk.pbF
    have hc := nat_le_real_ST p2
    push_cast at hc
    unfold valST
    linarith
  | B =>
    rw [gst_split_B]
    show (0 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G STk.paF b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G STk.pcF cur) ≤ valST G STk.pbF cur
    rw [zero_add, sum_valST, ← Finset.sum_mul]
    have h1 := red_T0_ST cur STk.paF
    have h2 := red_L0_ST cur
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
  | C =>
    rw [gst_split_C]
    show (1 : ℝ) + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G STk.pbF b ≤ valST G STk.pcF cur
    rw [sum_valST]
    have h2 := red_T1_ST cur STk.pbF
    have hc := nat_le_real_ST p3
    push_cast at hc
    unfold valST
    linarith

/-- The any-ending route checks at the check class of a block. -/
theorem ckQ (cur : G.Block) :
    let a := min cur.1.val 71
    let b := min (G.nx - 1 - cur.1.val) 71
    1000000000000000000000000000000 + STk.sumC 10 STk.t0Pk qaF a b + STk.sumC 21 STk.t1Pk qbF a b ≤
        1000000000000000000 * qaF (vixB G cur) ∧
    1000000000000000000000000000000 + STk.sumC 10 STk.t0Pk qaF a b +
        1000000000000 * STk.sumC 10 STk.n0Pk (fun _ => 1) a b * qcF (vixB G cur) ≤
        1000000000000000000 * qbF (vixB G cur) ∧
    1000000000000000000000000000000 + STk.sumC 21 STk.t1Pk qbF a b ≤ 1000000000000000000 * qcF (vixB G cur) := by
  have ha : min cur.1.val 71 < 72 := by omega
  have hb : min (G.nx - 1 - cur.1.val) 71 < 72 := by omega
  have h1 := chkQA_ST _ ha _ hb
  have h2 := chkQB_ST _ ha _ hb
  have h3 := chkQC_ST _ ha _ hb
  rw [vix_cc 71 (by norm_num)] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **Top route words**: route words with any ending, each move at the level of its block, sum to at most the
any-ending value of the class of the start column. -/
theorem route_any_ST (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) (fun _ => 1) N X cur ≤
      valST G (tabQGST X) cur := by
  refine GWsumE_le_blk (t2gG_nonneg epsB_ST_nonneg _ _) (fun X b => valST G (tabQGST X) b)
    (fun X b => valST_nonneg _ _) (fun X cur => ?_) N X cur
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨qa, qb, qc⟩ := ckQ cur
  cases X with
  | A =>
    rw [gst_split_A]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G qaF b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G qbF b) ≤ valST G qaF cur
    rw [sum_valST, sum_valST]
    have h1 := red_T0_ST cur qaF
    have h2 := red_T1_ST cur qbF
    have hc := nat_le_real_ST qa
    push_cast at hc
    unfold valST
    linarith
  | B =>
    rw [gst_split_B]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * valST G qaF b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * valST G qcF cur) ≤ valST G qbF cur
    rw [sum_valST, ← Finset.sum_mul]
    have h1 := red_T0_ST cur qaF
    have h2 := red_L0_ST cur
    have hc := nat_le_real_ST qb
    push_cast at hc
    unfold valST
    calc 1 + ((∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
            t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.step b) * (qaF (vixB G b) : ℝ)) / 1000000000000 +
          (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10), epsB G (869/181) 3.62e-4 b) *
            ((qcF (vixB G cur) : ℝ) / 1000000000000))
        ≤ 1 + ((STk.sumC 10 STk.t0Pk qaF (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) /
            (1000000000000 * 1000000) / 1000000000000 +
          (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) / 1000000 *
            ((qcF (vixB G cur) : ℝ) / 1000000000000)) := by gcongr
      _ = (1000000000000000000000000000000 +
            (STk.sumC 10 STk.t0Pk qaF (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) +
            1000000000000 * (STk.sumC 10 STk.n0Pk (fun _ => 1) (min cur.1.val 71) (min (G.nx - 1 - cur.1.val) 71) : ℝ) *
              (qcF (vixB G cur) : ℝ)) / 1000000000000000000000000000000 := by ring
      _ ≤ (1000000000000000000 * (qbF (vixB G cur) : ℝ)) / 1000000000000000000000000000000 := by gcongr
      _ = (qbF (vixB G cur) : ℝ) / 1000000000000 := by ring
  | C =>
    rw [gst_split_C]
    show (1 : ℝ) + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015 cur (.link b) * valST G qbF b ≤ valST G qcF cur
    rw [sum_valST]
    have h2 := red_T1_ST cur qbF
    have hc := nat_le_real_ST qc
    push_cast at hc
    unfold valST
    linarith

/-! ### The top part and the family rows -/

theorem rowChecksQ_ST : RowChecksS qaF := ⟨rowQK1_ST, rowQK2L_ST, rowQK2R_ST, rowQK3L_ST, rowQK3R_ST⟩

theorem rowChecksFQ_ST : RowChecksFS qaF := ⟨rowQK1f_ST, rowQK2fL_ST, rowQK2fR_ST, rowQK3L_ST, rowQK3R_ST⟩

theorem rowChecksF_ST : RowChecksS STk.abF := ⟨rowFK1_ST, rowFK2L_ST, rowFK2R_ST, rowFK3L_ST, rowFK3R_ST⟩

theorem rowChecksFF_ST : RowChecksFS STk.abF := ⟨rowFK1f_ST, rowFK2fL_ST, rowFK2fR_ST, rowFK3L_ST, rowFK3R_ST⟩

/-- A root's level times a class value is the generic column value at scale `10¹⁸`. -/
theorem epsV_eq (V : ℕ → ℕ) (e : G.Block) :
    epsB G (869/181) 3.62e-4 e * valST G V e = hcolS V 1000000000000000000 G.nx e.1.val := by
  unfold valST hcolS hNatS vixB
  rw [epsB_eq_ST]
  push_cast
  ring

/-- The bulk top value `ε_b QA(50, 50)`. -/
noncomputable def hBQST : ℝ := hBS qaF 1000000000000000000

/-- The bulk family value `h_B = ε_b αB(50, 50)`. -/
noncomputable def hBST : ℝ := hBS STk.abF 1000000000000000000

theorem hBQST_nonneg : 0 ≤ hBQST := hBS_nonneg _ (by norm_num)

theorem hBST_nonneg : 0 ≤ hBST := hBS_nonneg _ (by norm_num)

/-- **The top row sums** (jumps with `(R)`). -/
theorem top_rowST (c : G.Block) (T : Finset G.Block) (hT : ∀ e ∈ T, 12 ≤ G.blockDist c e) :
    ∑ e ∈ T, jwT354 c e * (epsB G (869/181) 3.62e-4 e * valST G qaF e) ≤ hBQST * JbdT354 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsV_eq]]
  exact rowsumS qaF (by norm_num) rowChecksQ_ST c T hT

/-- **The top row sums** (exempt jumps). -/
theorem top_row_fullST (c : G.Block) (T : Finset G.Block) :
    ∑ e ∈ T, jwT354 c e * (epsB G (869/181) 3.62e-4 e * valST G qaF e) ≤ hBQST * JFbdT354 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [epsV_eq]]
  exact rowsum_fullS qaF (by norm_num) rowChecksFQ_ST c T

/-- **The family row sums** (jumps with `(R)`): a jump to a landing root, the root's level and its family factor. -/
theorem rowsum_ST (c : G.Block) (T : Finset G.Block) (hT : ∀ e ∈ T, 12 ≤ G.blockDist c e) :
    ∑ e ∈ T, jwT354 c e * (epsB G (869/181) 3.62e-4 e * FcST G e) ≤ hBST * JbdT354 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [show FcST G e = valST G STk.abF e from rfl, epsV_eq]]
  exact rowsumS STk.abF (by norm_num) rowChecksF_ST c T hT

/-- **The family row sums** (exempt jumps). -/
theorem rowsum_fullST (c : G.Block) (T : Finset G.Block) :
    ∑ e ∈ T, jwT354 c e * (epsB G (869/181) 3.62e-4 e * FcST G e) ≤ hBST * JFbdT354 := by
  rw [Finset.sum_congr rfl fun e _ => by rw [show FcST G e = valST G STk.abF e from rfl, epsV_eq]]
  exact rowsum_fullS STk.abF (by norm_num) rowChecksFF_ST c T

theorem abF_bulk : STk.abF (STk.vix 50 50) = 185913401265 := by
  decide +kernel

theorem qaF_bulk : qaF (STk.vix 50 50) = 4679960135384 := by
  decide +kernel

theorem hBST_eq : hBST = 362 * 185913401265 / 1000000000000000000 := by
  unfold hBST hBS hBNS
  rw [abF_bulk]
  push_cast
  ring

theorem hBQST_eq : hBQST = 362 * 4679960135384 / 1000000000000000000 := by
  unfold hBQST hBS hBNS
  rw [qaF_bulk]
  push_cast
  ring

/-- `r = JbdT354 · e^{λ off} · h_B ≤ 0.9071`. -/
theorem r_ST : JbdT354 * Real.exp (0.028 * 24.6) * hBST ≤ 0.9071 := by
  have h1 := Jbd_leT354
  have h2 := exp_off_leT354
  have h3 : (0 : ℝ) ≤ JbdT354 := JbdT354_nonneg
  have h4 := (Real.exp_pos (0.028 * 24.6)).le
  rw [hBST_eq]
  have h5 : JbdT354 * Real.exp (0.028 * 24.6) ≤ 6767.8 * 1.9914 :=
    mul_le_mul h1 h2 h4 (by norm_num)
  nlinarith

/-- `r1 = JFbdT354 · e^{λ off} · h_B ≤ 0.9592`. -/
theorem r1_ST : JFbdT354 * Real.exp (0.028 * 24.6) * hBST ≤ 0.9592 := by
  have h1 := JFbd_leT354
  have h2 := exp_off_leT354
  have h3 : (0 : ℝ) ≤ JFbdT354 := JFbdT354_nonneg
  have h4 := (Real.exp_pos (0.028 * 24.6)).le
  rw [hBST_eq]
  have h5 : JFbdT354 * Real.exp (0.028 * 24.6) ≤ 7156.5 * 1.9914 :=
    mul_le_mul h1 h2 h4 (by norm_num)
  nlinarith

end S3Geom

end QECML
