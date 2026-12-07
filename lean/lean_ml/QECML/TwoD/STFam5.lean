import QECML.TwoD.STFam4
import QECML.TwoD.T2TransferT354

/-!
# Stacked T2*: the family bound

* `witST`, `famST`: the tracked witness factor (`witAutTG` against `witValTG exST (WwST tw)`) and the tracked family
  factor (`famAutTG` against `famValTG (wmarkG 12 (WwST tw)) PST (RST tw tq)`) with per-block levels.
* `FamBST`, `famBST_of`: the family bound in key form with per-block levels at the T2* parameters (`μ = 0.0294`,
  `s = 0.015`, keys `KeyOKT354`), from the tracked witness and family factors (the encoding of `fam_boundTG`).
* `famBST_ST`: for packed tables passing the kernel's checks (`KU`, `KT`), the family keys from any root `r0` weigh at
  most `FcST G r0 = αB(r0)`, each counted block at its own level `epsB G (869/181) 3.62e-4`, on every code with `D = 6`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom} {tw tq : ℕ → ℕ}

theorem RST_nonneg (hU : KU) (h : KT tw tq) (x : St4) (r cur : G.Block) : 0 ≤ RST G tw tq x r cur := by
  cases x with
  | B =>
    show 0 ≤ (if r = cur then RAC G tw tq .B r cur else _)
    split_ifs
    · exact RAC_nonneg hU h _ _ _
    · refine Finset.sum_nonneg fun m _ => ?_
      split_ifs
      · exact mul_nonneg (t2gG_nonneg epsB_ST_nonneg _ _ _ _) (add_nonneg
          (mul_nonneg (wmarkG_nonneg 12 (WwST_nonneg tw) _ _) (PST_nonneg _ _)) (RAC_nonneg hU h _ _ _))
      · exact le_rfl
  | A1 =>
    show 0 ≤ RAC G tw tq .A1 r cur
    exact RAC_nonneg hU h _ _ _
  | A2 =>
    show 0 ≤ RAC G tw tq .A2 r cur
    exact RAC_nonneg hU h _ _ _
  | C =>
    show 0 ≤ RAC G tw tq .C r cur
    exact RAC_nonneg hU h _ _ _

/-- **The tracked witness factor with per-block levels.** -/
theorem witST (hD : G.D = 6) (hU : KU) (h : KT tw tq) (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block) :
    (witAutTG (G := G) 6 10 21 12 (epsB G (869/181) 3.62e-4)).V N q cur ≤ witValTG (exST G) (WwST G tw) q cur :=
  witAutTG_le epsB_ST_nonneg (exST G) exST_nonneg (fun x cur => by
      have h1 := exc_ST hD hU x cur
      rwa [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD] at h1)
    (WwST G tw) (WwST_nonneg tw) (fun u cur => by
      have h1 := walk_ST hD hU h.tw_ok h.leW u cur
      rwa [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, show 16 + 2 - G.D = 12 by omega,
        hD] at h1)
    N q cur

/-- **The tracked family factor with per-block levels.** -/
theorem famST (hD : G.D = 6) (hU : KU) (h : KT tw tq) (N : ℕ) (q : St4 × Bool × G.Block × G.Block)
    (cur : G.Block) :
    (famAutTG (G := G) 6 10 21 (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) (wmarkG 12 (WwST G tw))).V N q cur ≤
      famValTG (wmarkG 12 (WwST G tw)) (PST G) (RST G tw tq) q cur :=
  famAutTG_le (t2gG_nonneg epsB_ST_nonneg _ _) (fun r b => wmarkG_nonneg 12 (WwST_nonneg tw) r b) (PST G)
    (RST G tw tq) PST_nonneg (RST_nonneg hU h) (fun x cur => by
      have h1 := post_ST hD hU x cur
      rwa [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD] at h1)
    (pre_ST hU h) N q cur

/-- **The family bound with per-block levels** at the T2* parameters: for every root, the family keys from it weigh at
most `Fc r0` (each counted block but the root at its level `εf`; without the root's level and the jump). -/
def FamBST (G : S3Geom) (εf : G.Block → ℝ) (Fc : G.Block → ℝ) : Prop :=
  ∀ (r0 : G.Block) (K : Finset (G.Block × List G.Block × G.Block)), (∀ k ∈ K, KeyOKT354 r0 k) →
    ∑ k ∈ K, (k.2.1.tail.map εf).prod *
      Real.exp (0.0294 * (bl1 r0 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (r0.2.val : ℝ))) ≤ Fc r0

/-- `FamBST` from the tracked witness factor and the tracked family factor (the encoding of `fam_boundTG`). -/
theorem famBST_of (hD : G.D = 6) {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) {exV : St4 → G.Block → ℝ}
    {Ww : ℤ × ℤ → G.Block → ℝ} (hWw0 : ∀ u b, 0 ≤ Ww u b)
    (hwit : ∀ (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block),
      (witAutTG (G := G) 6 10 21 12 εf).V N q cur ≤ witValTG exV Ww q cur)
    (Fc : G.Block → ℝ)
    (hfam : ∀ (r0 : G.Block) (N : ℕ), (famAutTG (G := G) 6 10 21 (t2gG εf 0.0294 0.015) (wmarkG 12 Ww)).V N
      (.B, false, r0, r0) r0 ≤ Fc r0) :
    FamBST G εf Fc := by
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
  have hF := fam_boundTG (a0 := 5) (a1 := 16) hε (μ := 0.0294) (s := 0.015) (by norm_num) hSw hWw0
    (fun N q cur => by
      rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, show 16 + 2 - G.D = 12 by omega, hD]
      exact hwit N q cur) r0
    (fun N => by
      rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, show 16 + 2 - G.D = 12 by omega, hD]
      exact hfam r0 N)
    (K.image pick)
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
      Real.exp (0.0294 * (bl1 r0 (famKey f).2.2 : ℝ) + 0.015 * (((famKey f).2.2.2.val : ℝ) - (r0.2.val : ℝ))) =
      ((f.1.blocks ++ f.2.blocks).tail.map εf).prod *
        Real.exp (0.0294 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) := fun f => rfl
  rw [← key (pick k), (hpick k hk).1]

/-- **The family factor of a root**: `αB` at the value class of the root's column. -/
noncomputable def FcST (G : S3Geom) (r0 : G.Block) : ℝ := (STk.abF (vixB G r0) : ℝ) / 1000000000000

theorem FcST_nonneg (r0 : G.Block) : 0 ≤ FcST G r0 := by
  unfold FcST
  positivity

/-- **The stacked T2* family bound** on every code with `D = 6`: for packed tables passing the kernel's untracked and
tracked checks, the family keys from any root `r0` weigh at most `FcST G r0`, each counted block at its own level
`epsB G (869/181) 3.62e-4` (`1.738e-3` in the three columns at each side, `3.62e-4` in the bulk). -/
theorem famBST_ST (hD : G.D = 6) (hU : KU) (h : KT tw tq) : FamBST G (epsB G (869/181) 3.62e-4) (FcST G) := by
  refine famBST_of hD epsB_ST_nonneg (WwST_nonneg tw) (witST hD hU h) (FcST G) (fun r0 N => ?_)
  refine (famST hD hU h N (.B, false, r0, r0) r0).trans (le_of_eq ?_)
  show wmarkG 12 (WwST G tw) r0 r0 * PST G .B r0 + RST G tw tq .B r0 r0 = FcST G r0
  exact link_val r0

end S3Geom

end QECML
