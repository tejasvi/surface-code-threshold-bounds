import QECML.TwoD.T2Enc
import QECML.TwoD.T2TransferE329
import QECML.TwoD.T2EncK2

/-!
# The family bound of the T2 count at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`

`QECML.TwoD.T2Enc` at `ε = 3.29e-4`, `s = 0.015`; route words, witness marks, the witness automaton
`witAut` and the encodings are those of `T2Enc`.

* `witAut_leE329`: witness words weigh at most `witValE329`: walk states `((ε |S0|)^{c-k} + ε |S1| xB) / (1 - ε |S0|)`
  with `|S0| = 320`, `|S1| = 1728`, `xB = 0.014188`; excursion states `exValE329`.
* `fam_boundE329`, `fam_bound_encE329`, `famB_ofE329`: the family bound `FamBE329 G 0.19899` on every code with `D = 6`.
-/


open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The T2 move weights at the parameters of the T2 summation. -/
noncomputable abbrev tgE329 : G.Block → G.Move → ℝ := t2g 3.29e-4 0.0315 0.015

theorem famAut_gram_inlE329 (D A0 A1 : ℕ) : ∀ (x : St4) (p : Bool) (cur : G.Block) (ms : List G.Move)
    (rest : List (G.Move ⊕ Unit)),
    (famAutE329 (G := G) D A0 A1).Gram (x, p) cur (ms.map Sum.inl ++ rest) ↔
      st4Gram D A0 A1 x cur ms ∧ (famAutE329 (G := G) D A0 A1).Gram (st4Fin x ms, p) (endBlock cur ms) rest
  | x, p, cur, [], rest => by simp [st4Gram, st4Fin, endBlock]
  | x, p, cur, m :: ms, rest => by
    rw [List.map_cons, List.cons_append, WAut.Gram, st4Gram, endBlock_cons]
    have ih := famAut_gram_inlE329 D A0 A1 (St4.next x m) p (nextBlk cur m) ms rest
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.1 h2).1⟩, (ih.1 h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.2 ⟨h2, h3⟩⟩⟩

theorem famAut_wt_inlE329 (D A0 A1 : ℕ) : ∀ (x : St4) (p : Bool) (cur : G.Block) (ms : List G.Move)
    (rest : List (G.Move ⊕ Unit)),
    (famAutE329 (G := G) D A0 A1).wt (x, p) cur (ms.map Sum.inl ++ rest) =
      gwt tgE329 cur ms * (famAutE329 (G := G) D A0 A1).wt (st4Fin x ms, p) (endBlock cur ms) rest
  | x, p, cur, [], rest => by simp [gwt, st4Fin, endBlock]
  | x, p, cur, m :: ms, rest => by
    have ih := famAut_wt_inlE329 D A0 A1 (St4.next x m) p (nextBlk cur m) ms rest
    rw [List.map_cons, List.cons_append, endBlock_cons]
    show tgE329 cur m * (famAutE329 (G := G) D A0 A1).wt (St4.next x m, p) (nextBlk cur m) (ms.map Sum.inl ++ rest) =
      tgE329 cur m * gwt tgE329 (nextBlk cur m) ms *
        (famAutE329 (G := G) D A0 A1).wt (st4Fin (St4.next x m) ms, p) (endBlock (nextBlk cur m) ms) rest
    rw [ih]
    ring

theorem famAut_markAtE329 (D A0 A1 : ℕ) (cur : G.Block) (ms : List G.Move) (p : ℕ)
    (hg : st4Gram D A0 A1 .B cur ms) (hfin : st4Fin .B ms ≠ .B) :
    (famAutE329 (G := G) D A0 A1).Gram (.B, false) cur (markAt ms p) ∧
      (famAutE329 (G := G) D A0 A1).wt (.B, false) cur (markAt ms p) = gwt tgE329 cur ms * mkWE329 (st4Fin .B (ms.take p)) := by
  have hsplit : ms = ms.take p ++ ms.drop p := (List.take_append_drop p ms).symm
  rw [hsplit] at hg hfin
  rw [st4Gram_append] at hg
  rw [st4Fin_append] at hfin
  set x := st4Fin .B (ms.take p) with hx
  have hend : (famAutE329 (G := G) D A0 A1).wt (st4Fin x (ms.drop p), true)
      (endBlock (endBlock cur (ms.take p)) (ms.drop p)) [] = 1 := by
    show (famAutE329 (G := G) D A0 A1).e (st4Fin x (ms.drop p), true) = 1
    revert hfin
    cases st4Fin x (ms.drop p) <;> intro hfin <;> first | exact absurd rfl hfin | rfl
  refine ⟨?_, ?_⟩
  · unfold markAt
    rw [famAut_gram_inlE329]
    refine ⟨hg.1, ?_⟩
    refine ⟨trivial, ?_⟩
    have := (famAut_gram_inlE329 D A0 A1 x true (endBlock cur (ms.take p)) (ms.drop p) []).2 ⟨hg.2, trivial⟩
    rw [List.append_nil] at this
    exact this
  · unfold markAt
    rw [famAut_wt_inlE329]
    show gwt tgE329 cur (ms.take p) * (mkWE329 x * (famAutE329 (G := G) D A0 A1).wt (x, true) (endBlock cur (ms.take p))
      ((ms.drop p).map Sum.inl)) = _
    have h2 := famAut_wt_inlE329 D A0 A1 x true (endBlock cur (ms.take p)) (ms.drop p) []
    rw [List.append_nil] at h2
    rw [h2, hend]
    conv_rhs => rw [hsplit, gwt_append]
    ring

/-- Bellman values of the witness automaton: on-route walks of at least `c - k` more steps, or an off-route walk, a
link and an excursion. -/
noncomputable def witValE329 (c : ℕ) : ℕ ⊕ St4 → ℝ
  | .inl k => ((3.29e-4 * 320) ^ (c - k) + 3.29e-4 * 1728 * 0.014188) / (1 - 3.29e-4 * 320)
  | .inr x => exValE329 x

theorem witVal_nonnegE329 (c : ℕ) (q : ℕ ⊕ St4) : 0 ≤ witValE329 c q := by
  rcases q with k | x
  · exact div_nonneg (add_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (by norm_num)
  · cases x <;> norm_num [witValE329, exValE329]

/-- **The witness factor**: witness words from any state and block weigh at most `witValE329`. -/
theorem witAut_leE329 (hD : G.D = 6) (c N : ℕ) (q : ℕ ⊕ St4) (cur : G.Block) :
    (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).V N q cur ≤ witValE329 c q := by
  refine WAut.V_le _ (fun _ _ _ => by norm_num [witAut]) (witValE329 c) (fun q cur => ?_) (witVal_nonnegE329 c) N q cur
  rw [Fintype.sum_sum_type]
  rcases q with k | x
  · -- the walk: steps in `S0`, or the link to an excursion
    have hsteps : ∑ b : G.Block, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
        (.inl b) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur (.inl b) *
          witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k) (.inl b)) else 0) ≤
        3.29e-4 * 320 * witValE329 c (.inl (min (k + 1) c)) := by
      refine (sum_ite_bound
        (Q := fun b => (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur (.inl b))
        (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5) (fun b h => h)
        (g := fun b => (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur (.inl b))
        (w := fun b => witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k) (.inl b)))
        (fun _ => (3.29e-4 : ℝ)) (fun b => rfl) (fun b => by norm_num) (witVal_nonnegE329 c (.inl (min (k + 1) c)))
        (fun b _ => le_rfl)).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (card_S0_leE329 hD cur) (witVal_nonnegE329 c _)
    have hmoves : ∑ m : G.Move, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
        (.inr m) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur (.inr m) *
          witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k) (.inr m)) else 0) ≤
        3.29e-4 * 1728 * 0.014188 := by
      rw [sum_move]
      have h1 : ∑ b : G.Block, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
          (.inr (.step b)) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur
            (.inr (.step b)) * witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k)
              (.inr (.step b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h3 : ∑ b : G.Block, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
          (.inr (.leaf b)) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur
            (.inr (.leaf b)) * witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k)
              (.inr (.leaf b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h2 : ∑ b : G.Block, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
          (.inr (.link b)) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur
            (.inr (.link b)) * witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k)
              (.inr (.link b))) else 0) ≤ 3.29e-4 * 1728 * 0.014188 := by
        refine (sum_ite_bound
          (Q := fun b => (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inl k) cur
            (.inr (.link b)))
          (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16) (fun b h => h)
          (g := fun b => (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inl k) cur (.inr (.link b)))
          (w := fun b => witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inl k)
            (.inr (.link b))))
          (fun _ => (3.29e-4 : ℝ)) (fun b => rfl) (fun b => by norm_num) (witVal_nonnegE329 c (.inr .B))
          (fun b _ => le_rfl)).trans ?_
        rw [mul_comm]
        have := mul_le_mul_of_nonneg_right (card_S1_leE329 hD cur) (witVal_nonnegE329 c (.inr .B))
        refine this.trans (le_of_eq ?_)
        norm_num [witValE329, exValE329]
      rw [h1, h3]
      linarith
    have he : (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).e (.inl k) = if c ≤ k then 1 else 0 := rfl
    rw [he]
    refine le_trans (add_le_add le_rfl (add_le_add hsteps hmoves)) ?_
    simp only [witValE329]
    by_cases hck : c ≤ k
    · rw [ite_eq_left hck, show min (k + 1) c = c by omega, Nat.sub_self, show c - k = 0 by omega, pow_zero]
      norm_num
    · rw [ite_eq_right hck, show min (k + 1) c = k + 1 by omega]
      have hck' : c - k = (c - (k + 1)) + 1 := by omega
      rw [hck', pow_succ]
      generalize (3.29e-4 * 320 : ℝ) ^ (c - (k + 1)) = t
      apply le_of_eq
      field_simp
      ring
  · -- the excursion: the Bellman inequality of the excursion automaton
    have hwalk : ∑ b : G.Block, (if (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).allowed (.inr x) cur
        (.inl b) then (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).g (.inr x) cur (.inl b) *
          witValE329 c ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) c 3.29e-4).nq (.inr x) (.inl b)) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
    rw [hwalk, zero_add]
    have hm := st4_moves_le (gm := fun _ _ => (3.29e-4 : ℝ)) (fun _ _ => by norm_num)
      (fun cur => card_S0_leE329 hD cur) (fun cur => card_S1_leE329 hD cur) (fun cur => card_S0_leE329 hD cur) exValE329
      (fun q => by cases q <;> norm_num [exValE329]) x cur
    show (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed G.D (G.D - 1 + 5) (G.D - 1 + 16) x cur m then (3.29e-4 : ℝ) * exValE329 (St4.next x m)
        else 0) ≤ exValE329 x
    cases x with
    | B =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
      refine hm.trans ?_
      norm_num [exValE329]
    | A1 =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
      refine hm.trans ?_
      norm_num [exValE329]
    | A2 =>
      simp only [↓reduceIte] at hm ⊢
      have e2 : exValE329 St4.A2 = 1.1267 := rfl
      have e1 : exValE329 St4.B = 0.014188 := rfl
      rw [e2, e1] at hm
      rw [e2]
      linarith
    | C =>
      simp only [reduceCtorEq, ↓reduceIte, zero_add] at hm ⊢
      refine hm.trans ?_
      norm_num [exValE329]

theorem witVal_cminE329 (x : St4) : witValE329 (cmin x) (.inl 0) = mkWE329 x := by
  cases x <;> norm_num [witValE329, cmin, mkWE329]

theorem famAut_g_nonnegE329 (D A0 A1 : ℕ) (q : St4 × Bool) (cur : G.Block) (t : G.Move ⊕ Unit) :
    0 ≤ (famAutE329 (G := G) D A0 A1).g q cur t := by
  obtain ⟨x, p⟩ := q
  rcases t with m | u
  · exact t2g_nonneg (by norm_num) _ _ _ _
  · exact mkW_nonnegE329 x

theorem famAut_e_nonnegE329 (D A0 A1 : ℕ) (q : St4 × Bool) : 0 ≤ (famAutE329 (G := G) D A0 A1).e q := by
  obtain ⟨x, p⟩ := q
  cases x <;> cases p <;> norm_num [famAutE329]

/-- **The family bound** (at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`, `μ = 0.0315`, `s = 0.015`):
over a finite set of valid family units from a root `r0` on which the encoding `famEnc` is injective, the weights
`ε^{(counted blocks) - 1} e^{μ |r0 - exit|_1 + s (exit_y - r0_y)}` sum to at most `famValE329 (B, false) = 0.19899`. -/
theorem fam_boundE329 (hD : G.D = 6) (r0 : G.Block) (F : Finset (G.CRoute × G.Wit))
    (hF : ∀ f ∈ F, f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
      f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1)
    (hinj : Set.InjOn famEnc (F : Set (G.CRoute × G.Wit))) :
    ∑ f ∈ F, (3.29e-4 : ℝ) ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
      Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
      famValE329 (.B, false) := by
  have hSw : G.D - 1 + 5 < 16 + 2 - G.D := by omega
  set mw : G.CRoute × G.Wit → List (G.Move ⊕ Unit) := fun f => markAt f.1.word (markPos f.1 f.2) with hmw
  -- the facts of one family unit
  have hunit : ∀ f ∈ F,
      (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).Gram (.B, false) r0 (mw f) ∧
      (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).wt (.B, false) r0 (mw f) =
        gwt tgE329 r0 f.1.word * mkWE329 (st4Fin .B (splitMark (mw f)).1) ∧
      f.1.word = (splitMark (mw f)).1 ++ (splitMark (mw f)).2 ∧
      endBlock r0 f.1.word = f.1.last ∧
      (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (splitMark (mw f)).1)) 3.29e-4).Gram (.inl 0)
        (markBlock r0 (splitMark (mw f)).1) (witWord f.2) ∧
      (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (splitMark (mw f)).1)) 3.29e-4).e
        ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (splitMark (mw f)).1)) 3.29e-4).fq
          (.inl 0) (witWord f.2)) = 1 := by
    intro f hf
    obtain ⟨cr, wt⟩ := f
    obtain ⟨hr0, hok, hwok⟩ : cr.r 0 = r0 ∧ cr.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
        wt.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) cr := hF (cr, wt) hf
    obtain ⟨hg, hfin, hend⟩ := word_run hok
    rw [hr0] at hg hend
    have hsp : splitMark (mw (cr, wt)) = (cr.word.take (markPos cr wt), cr.word.drop (markPos cr wt)) :=
      splitMark_markAt _ _
    obtain ⟨hgram, hwt⟩ := famAut_markAtE329 G.D (G.D - 1 + 5) (G.D - 1 + 16) r0 cr.word (markPos cr wt) hg hfin
    rw [hsp]
    refine ⟨hgram, hwt, (List.take_append_drop _ _).symm, hend, ?_⟩
    -- the mark: cluster, offset, state and branch block
    have hjb : wt.jx ≤ cr.n ∧ (cr.a wt.jx = [] → cr.lf wt.jx = some wt.xb ∨ wt.xb = cr.r wt.jx) ∧
        (cr.a wt.jx ≠ [] → wt.xb ∈ cr.r wt.jx :: cr.a wt.jx) := by
      cases wt with
      | on j xb w =>
        obtain ⟨hj, hif, -, -⟩ := hwok
        show j ≤ cr.n ∧ (cr.a j = [] → cr.lf j = some xb ∨ xb = cr.r j) ∧ (cr.a j ≠ [] → xb ∈ cr.r j :: cr.a j)
        refine ⟨hj, fun ha => ?_, fun ha => ?_⟩
        · rw [ite_eq_left ha] at hif
          exact Or.inl hif
        · rw [ite_eq_right ha] at hif
          exact hif
      | off jx xb w ex =>
        obtain ⟨hj, hif, -⟩ := hwok
        show jx ≤ cr.n ∧ (cr.a jx = [] → cr.lf jx = some xb ∨ xb = cr.r jx) ∧
          (cr.a jx ≠ [] → xb ∈ cr.r jx :: cr.a jx)
        refine ⟨hj, fun ha => ?_, fun ha => ?_⟩
        · rw [ite_eq_left ha] at hif
          rcases hif with h | h
          · exact Or.inl h
          · exact Or.inr h.1
        · rw [ite_eq_right ha] at hif
          exact hif
    obtain ⟨hj, hbr0, hbr1⟩ := hjb
    obtain ⟨hk, hmb, hstB, hstAC⟩ := mark_run hok hj hbr0 hbr1
    have htake : cr.word.take (markPos cr wt) = cr.preW wt.jx ++ (cr.segW wt.jx).take (markOff cr wt.jx wt.xb) :=
      take_markPos hj hk
    have hst : st4Fin .B (cr.word.take (markPos cr wt)) =
        st4Fin .B ((cr.segW wt.jx).take (markOff cr wt.jx wt.xb)) := by
      rw [htake, st4Fin_append, (preW_run hok wt.jx hj).2.1]
    have hxb : markBlock r0 (cr.word.take (markPos cr wt)) = wt.xb := by
      rw [htake, ← hr0]
      exact hmb
    show (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 3.29e-4).Gram
        (.inl 0) (markBlock r0 (cr.word.take (markPos cr wt))) (witWord wt) ∧
      (witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 3.29e-4).e
        ((witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 3.29e-4).fq
          (.inl 0) (witWord wt)) = 1
    rw [hst, hxb]
    refine wit_run hSw hwok _ 3.29e-4 (fun j xb w he => ?_)
    subst he
    obtain ⟨-, -, hch, hspan⟩ := hwok
    exact walk_cmin hSw hch hspan hstB hstAC
  -- the weight of a unit against its route word and witness word
  have hW : ∀ f ∈ F, (3.29e-4 : ℝ) ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
      Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
      gwt tgE329 r0 f.1.word * (3.29e-4 : ℝ) ^ (witWord f.2).length := by
    intro f hf
    have hend := (hunit f hf).2.2.2.1
    have hlen : (f.1.blocks ++ f.2.blocks).length - 1 = f.1.word.length + (witWord f.2).length := by
      rw [List.length_append, blocks_length, witWord_length]
      omega
    rw [hlen, pow_add, show (tgE329 : G.Block → G.Move → ℝ) = t2g 3.29e-4 0.0315 0.015 from rfl, gwt_t2g, hend]
    have hb : (bl1 r0 f.1.last : ℝ) ≤ (rnorm r0 f.1.word : ℝ) := by
      have := bdl1_le_rnorm r0 f.1.word
      rw [hend] at this
      exact_mod_cast this
    have hexp : Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
        Real.exp (0.0315 * (rnorm r0 f.1.word : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
      Real.exp_le_exp.2 (by linarith)
    have hp1 : (0 : ℝ) ≤ (3.29e-4 : ℝ) ^ f.1.word.length := pow_nonneg (by norm_num) _
    have hp2 : (0 : ℝ) ≤ (3.29e-4 : ℝ) ^ (witWord f.2).length := pow_nonneg (by norm_num) _
    calc (3.29e-4 : ℝ) ^ f.1.word.length * (3.29e-4 : ℝ) ^ (witWord f.2).length *
          Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val))
        ≤ (3.29e-4 : ℝ) ^ f.1.word.length * (3.29e-4 : ℝ) ^ (witWord f.2).length *
          Real.exp (0.0315 * (rnorm r0 f.1.word : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hp1 hp2)
      _ = _ := by ring
  refine (Finset.sum_le_sum hW).trans ?_
  -- group the units by their marked word
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image mw) (g := mw)
    (fun f hf => Finset.mem_image_of_mem mw hf)]
  have hfib : ∀ m ∈ F.image mw, ∑ f ∈ F with mw f = m, gwt tgE329 r0 f.1.word * (3.29e-4 : ℝ) ^ (witWord f.2).length ≤
      (famAutE329 (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16)).wt (.B, false) r0 m := by
    intro m hm
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨-, hwt0, hword0, -, -, -⟩ := hunit f0 hf0
    have hword : ∀ f ∈ F.filter (fun f => mw f = mw f0), f.1.word = f0.1.word := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      rw [(hunit f hfm.1).2.2.1, hfm.2, ← hword0]
    -- the witness words of the fiber
    set x0 := st4Fin .B (splitMark (mw f0)).1 with hx0
    set b0 := markBlock r0 (splitMark (mw f0)).1 with hb0
    set M := witAut (G := G) G.D (G.D - 1 + 5) (G.D - 1 + 16) (cmin x0) 3.29e-4 with hM
    have hwt : ∀ f ∈ F.filter (fun f => mw f = mw f0),
        (3.29e-4 : ℝ) ^ (witWord f.2).length = M.wt (.inl 0) b0 (witWord f.2) := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      have he := (hunit f hfm.1).2.2.2.2.2
      rw [hfm.2] at he
      rw [WAut.wt_const M (ε := 3.29e-4) (fun _ _ _ => rfl),
        show M.e (M.fq (.inl 0) (witWord f.2)) = 1 from he, mul_one]
    have hinjw : Set.InjOn (fun f : G.CRoute × G.Wit => witWord f.2)
        ((F.filter (fun f => mw f = mw f0) : Finset _) : Set (G.CRoute × G.Wit)) := by
      intro f hfm f' hfm' hww
      have hww' : witWord f.2 = witWord f'.2 := hww
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hfm hfm'
      refine hinj hfm.1 hfm'.1 ?_
      have hr := (hF f hfm.1).1
      have hr' := (hF f' hfm'.1).1
      have hw1 : f.1.word = f'.1.word := by
        rw [(hunit f hfm.1).2.2.1, (hunit f' hfm'.1).2.2.1, hfm.2, hfm'.2]
      have hl1 : f.1.last = f'.1.last := by
        rw [← (hunit f hfm.1).2.2.2.1, ← (hunit f' hfm'.1).2.2.2.1, hw1]
      have hb1 : f.1.blocks ++ f.2.blocks = f'.1.blocks ++ f'.2.blocks := by
        rw [blocks_eq, blocks_eq, ← witWord_blocks, ← witWord_blocks, hr, hr', hw1, hww']
      show (f.1.r 0, f.1.blocks ++ f.2.blocks, f.1.last, mw f, witWord f.2) =
        (f'.1.r 0, f'.1.blocks ++ f'.2.blocks, f'.1.last, mw f', witWord f'.2)
      rw [hr, hr', hb1, hl1, hfm.2, hfm'.2, hww']
    have hwfib : ∑ f ∈ F with mw f = mw f0, (3.29e-4 : ℝ) ^ (witWord f.2).length ≤ mkWE329 x0 := by
      rw [Finset.sum_congr rfl hwt, ← Finset.sum_image hinjw]
      refine (WAut.sum_wt_le M (fun _ _ _ => (show (0 : ℝ) ≤ 3.29e-4 by norm_num)) (witAut_e_nonneg _ _ _ _ _)
        (((F.filter (fun f => mw f = mw f0)).image (fun f : G.CRoute × G.Wit => witWord f.2)).sup List.length)
        (.inl 0) b0 _ ?_).trans ?_
      · intro u hu
        obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_filter] at hfm
        have hgw := (hunit f hfm.1).2.2.2.2.1
        rw [hfm.2] at hgw
        exact ⟨hgw, Finset.le_sup (f := List.length) hu⟩
      · exact (witAut_leE329 hD (cmin x0) _ (.inl 0) b0).trans (le_of_eq (witVal_cminE329 x0))
    rw [hwt0]
    calc ∑ f ∈ F with mw f = mw f0, gwt tgE329 r0 f.1.word * (3.29e-4 : ℝ) ^ (witWord f.2).length
        = gwt tgE329 r0 f0.1.word * ∑ f ∈ F with mw f = mw f0, (3.29e-4 : ℝ) ^ (witWord f.2).length := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hfm => ?_
          rw [hword f hfm]
      _ ≤ gwt tgE329 r0 f0.1.word * mkWE329 x0 :=
          mul_le_mul_of_nonneg_left hwfib (gwt_nonneg (t2g_nonneg (by norm_num) _ _) _ _)
  refine (Finset.sum_le_sum hfib).trans ?_
  -- the family automaton
  refine (WAut.sum_wt_le _ (famAut_g_nonnegE329 _ _ _) (famAut_e_nonnegE329 _ _ _) ((F.image mw).sup List.length)
    (.B, false) r0 (F.image mw) ?_).trans (famAut_leE329 hD _ _ _)
  intro m hm
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hm
  exact ⟨(hunit f hf).1, Finset.le_sup (f := List.length) hm⟩

/-- **The family bound over encodings**: over a finite set of encodings of valid family units from `r0`, the
weights (functions of the encoding: its counted blocks and its exit cover) sum to at most `famValE329 (B, false)`. -/
theorem fam_bound_encE329 (hD : G.D = 6) (r0 : G.Block)
    (E : Finset (G.Block × List G.Block × G.Block × List (G.Move ⊕ Unit) × List (G.Block ⊕ G.Move)))
    (hE : ∀ e ∈ E, ∃ f : G.CRoute × G.Wit, f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
      f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1 ∧ famEnc f = e) :
    ∑ e ∈ E, (3.29e-4 : ℝ) ^ (e.2.1.length - 1) *
      Real.exp (0.0315 * (bl1 r0 e.2.2.1 : ℝ) + 0.015 * ((e.2.2.1.2.val : ℝ) - r0.2.val)) ≤ famValE329 (.B, false) := by
  classical
  let P : G.CRoute × G.Wit → Prop := fun f => f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
    f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1
  let dflt : G.CRoute × G.Wit := (⟨0, fun _ => r0, fun _ => [], fun _ => none⟩, .on 0 r0 [])
  let pick : (G.Block × List G.Block × G.Block × List (G.Move ⊕ Unit) × List (G.Block ⊕ G.Move)) →
      G.CRoute × G.Wit := fun e => if h : ∃ f, P f ∧ famEnc f = e then Classical.choose h else dflt
  have hpick : ∀ e ∈ E, P (pick e) ∧ famEnc (pick e) = e := by
    intro e he
    obtain ⟨f, h1, h2, h3, h4⟩ := hE e he
    have h : ∃ f, P f ∧ famEnc f = e := ⟨f, ⟨h1, h2, h3⟩, h4⟩
    have hp : pick e = Classical.choose h := dite_eq_left h
    rw [hp]
    exact Classical.choose_spec h
  have hinjE : Set.InjOn pick (E : Set _) := fun e he e' he' h => by
    rw [← (hpick e he).2, ← (hpick e' he').2, h]
  have hF := fam_boundE329 hD r0 (E.image pick) (fun f hf => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
      exact (hpick e he).1)
    (fun f hf f' hf' h => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf')
      rw [(hpick e he).2, (hpick e' he').2] at h
      rw [h])
  rw [Finset.sum_image hinjE] at hF
  refine le_of_eq_of_le (Finset.sum_congr rfl fun e he => ?_) hF
  have key : ∀ f : G.CRoute × G.Wit, (3.29e-4 : ℝ) ^ ((famEnc f).2.1.length - 1) *
      Real.exp (0.0315 * (bl1 r0 (famEnc f).2.2.1 : ℝ) + 0.015 * (((famEnc f).2.2.1.2.val : ℝ) - r0.2.val)) =
      (3.29e-4 : ℝ) ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
        Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) := fun f => rfl
  rw [← key (pick e), (hpick e he).2]

/-- **The family bound in key form** (`FamBE329` of `T2TransferE329`): the family keys from any landing root weigh at most
`famValE329 (B, false) = 0.19899`. The key is part of the encoding, so one family per key gives an injective encoding. -/
theorem famB_ofE329 (hD : G.D = 6) : FamBE329 G 0.19899 := by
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
  have hF := fam_boundE329 hD r0 (K.image pick) (fun f hf => by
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
  have key : ∀ f : G.CRoute × G.Wit, (3.29e-4 : ℝ) ^ ((famKey f).2.1.length - 1) *
      Real.exp (0.0315 * (bl1 r0 (famKey f).2.2 : ℝ) + 0.015 * (((famKey f).2.2.2.val : ℝ) - (r0.2.val : ℝ))) =
      (3.29e-4 : ℝ) ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
        Real.exp (0.0315 * (bl1 r0 f.1.last : ℝ) + 0.015 * ((f.1.last.2.val : ℝ) - r0.2.val)) := fun f => rfl
  rw [← key (pick k), (hpick k hk).1]

end S3Geom

end QECML
