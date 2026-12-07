import QECML.TwoD.T2Col

/-!
# Tracked automata with per-block levels

The tracked witness and family automata of `T2Track` and `T2TrackFam` (witness walks tracked by their displacement
from the root of the witness cluster; family words with the root of the current cluster in the state), with every
counted block at its own level, as in `T2Col`.

* `witAutTG`, `witValTG`, `witAutTG_le`: tracked witness words, each token weighted by the level of its block, against
  walk values `Ww u cur` that depend on the displacement `u` of the current block from the root and on the current
  block.
* `famAutTG`, `famValTG`, `famAutTG_le`: tracked family words whose mark weighs `Mk r mb` (the root `r` of the current
  cluster and the branch block `mb`), against the values `Mk r mb · P x cur + R x r cur` before the mark and `P x cur`
  after it.
* `wmarkG`, `fam_boundTG`: the family bound with per-block levels, from the tracked witness factor and the tracked
  family factor.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

theorem disp_trans (r cur b : G.Block) : disp r b = disp r cur + disp cur b := by
  simp only [disp, Prod.mk_add_mk]
  congr 1 <;> ring

/-! ### The tracked witness automaton with per-block weights -/

/-- **Tracked witness words with per-block weights**: the words of `witAutT`, each token weighted by the level `εf` of
its block. -/
noncomputable def witAutTG (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) :
    WAut G ((G.Block × Bool) ⊕ St4) (G.Block ⊕ G.Move) :=
  { witAutT D A0 A1 Sw 0 with g := fun _ _ t => εf (witBlk t) }

theorem witAutTG_gram (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) (ε : ℝ) : ∀ (q : (G.Block × Bool) ⊕ St4)
    (cur : G.Block) (w : List (G.Block ⊕ G.Move)),
    (witAutTG (G := G) D A0 A1 Sw εf).Gram q cur w ↔ (witAutT (G := G) D A0 A1 Sw ε).Gram q cur w
  | _, _, [] => Iff.rfl
  | _, _, _ :: ts => and_congr Iff.rfl (witAutTG_gram D A0 A1 Sw εf ε _ _ ts)

theorem witAutTG_fq (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) (ε : ℝ) : ∀ (q : (G.Block × Bool) ⊕ St4)
    (w : List (G.Block ⊕ G.Move)),
    (witAutTG (G := G) D A0 A1 Sw εf).fq q w = (witAutT (G := G) D A0 A1 Sw ε).fq q w
  | _, [] => rfl
  | _, _ :: ts => witAutTG_fq D A0 A1 Sw εf ε _ ts

theorem witAutTG_e (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) (ε : ℝ) (q : (G.Block × Bool) ⊕ St4) :
    (witAutTG (G := G) D A0 A1 Sw εf).e q = (witAutT (G := G) D A0 A1 Sw ε).e q := rfl

/-- The weight of a word of `witAutTG`: the product of its blocks' levels times the end weight. -/
theorem witAutTG_wt (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) : ∀ (q : (G.Block × Bool) ⊕ St4) (cur : G.Block)
    (w : List (G.Block ⊕ G.Move)),
    (witAutTG (G := G) D A0 A1 Sw εf).wt q cur w =
      (w.map (fun t => εf (witBlk t))).prod * (witAutTG (G := G) D A0 A1 Sw εf).e
        ((witAutTG (G := G) D A0 A1 Sw εf).fq q w)
  | q, _, [] => by simp [WAut.wt, WAut.fq]
  | q, cur, t :: ts => by
    rw [WAut.wt, witAutTG_wt D A0 A1 Sw εf _ _ ts]
    simp only [WAut.fq, List.map_cons, List.prod_cons]
    show εf (witBlk t) * _ = _
    ring

theorem witAutTG_e_nonneg (D A0 A1 Sw : ℕ) (εf : G.Block → ℝ) (q : (G.Block × Bool) ⊕ St4) :
    0 ≤ (witAutTG (G := G) D A0 A1 Sw εf).e q :=
  witAutT_e_nonneg D A0 A1 Sw 0 q

/-- Bellman values of the tracked witness automaton with per-block weights: `[f] + Ww (cur - r) cur` in the walk
state `(r, f)`, `exV x cur` in the excursion state `x`. -/
noncomputable def witValTG (exV : St4 → G.Block → ℝ) (Ww : ℤ × ℤ → G.Block → ℝ) :
    (G.Block × Bool) ⊕ St4 → G.Block → ℝ
  | .inl (r, f), cur => (if f then 1 else 0) + Ww (disp r cur) cur
  | .inr x, cur => exV x cur

/-- **The tracked witness factor with per-block weights**: if the walk values `Ww` satisfy the one-move inequality at
every displacement `u` and block `cur` (steps to the blocks `b` at offset `D..A0`, each ending there when
`Sw ≤ |u + (b - cur)|∞`, plus links to the blocks at offset `D..A1`, each starting an excursion) and the excursion
values satisfy their Bellman inequalities, then tracked witness words from any state and block weigh at most
`witValTG`. -/
theorem witAutTG_le {D A0 A1 Sw : ℕ} {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b)
    (exV : St4 → G.Block → ℝ) (hexV0 : ∀ x cur, 0 ≤ exV x cur)
    (hexV : ∀ (x : St4) (cur : G.Block), (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then εf m.blk * exV (St4.next x m) (nextBlk cur m) else 0) ≤
        exV x cur)
    (Ww : ℤ × ℤ → G.Block → ℝ) (hWw0 : ∀ u b, 0 ≤ Ww u b)
    (hWw : ∀ (u : ℤ × ℤ) (cur : G.Block),
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
        εf b * ((if Sw ≤ linf (u + disp cur b) then (1 : ℝ) else 0) + Ww (u + disp cur b) b) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), εf b * exV .B b ≤ Ww u cur) :
    ∀ (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block),
      (witAutTG (G := G) D A0 A1 Sw εf).V N q cur ≤ witValTG exV Ww q cur := by
  have hval0 : ∀ q cur, 0 ≤ witValTG (G := G) exV Ww q cur := by
    intro q cur
    rcases q with ⟨r, f⟩ | x
    · exact add_nonneg (by split_ifs <;> norm_num) (hWw0 _ _)
    · exact hexV0 x cur
  refine WAut.V_le_blk _ (fun _ _ t => hε _) (witValTG exV Ww) (fun q cur => ?_) hval0
  rw [Fintype.sum_sum_type]
  rcases q with ⟨r, f⟩ | x
  · -- the walk: steps in `S0` (flag of the next block), or the link to an excursion
    have hsteps : ∑ b : G.Block, (if (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inl b) then
        (witAutTG (G := G) D A0 A1 Sw εf).g (.inl (r, f)) cur (.inl b) *
          witValTG exV Ww ((witAutTG (G := G) D A0 A1 Sw εf).nq (.inl (r, f)) (.inl b))
            ((witAutTG (G := G) D A0 A1 Sw εf).nb cur (.inl b)) else 0) =
        ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
          εf b * ((if Sw ≤ linf (disp r cur + disp cur b) then (1 : ℝ) else 0) +
            Ww (disp r cur + disp cur b) b) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0
      · rw [ite_eq_left (show (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inl b) from h),
          ite_eq_left h]
        show εf b * ((if decide (Sw ≤ G.blockDist r b) = true then (1 : ℝ) else 0) + Ww (disp r b) b) = _
        rw [blockDist_eq_linf r b, ← disp_trans r cur b]
        simp only [decide_eq_true_eq]
      · rw [ite_eq_right (show ¬ (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inl b) from h),
          ite_eq_right h]
    have hmoves : ∑ m : G.Move, (if (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inr m) then
        (witAutTG (G := G) D A0 A1 Sw εf).g (.inl (r, f)) cur (.inr m) *
          witValTG exV Ww ((witAutTG (G := G) D A0 A1 Sw εf).nq (.inl (r, f)) (.inr m))
            ((witAutTG (G := G) D A0 A1 Sw εf).nb cur (.inr m)) else 0) =
        ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), εf b * exV .B b := by
      rw [sum_move]
      have h1 : ∑ b : G.Block, (if (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inr (.step b))
          then (witAutTG (G := G) D A0 A1 Sw εf).g (.inl (r, f)) cur (.inr (.step b)) *
            witValTG exV Ww ((witAutTG (G := G) D A0 A1 Sw εf).nq (.inl (r, f)) (.inr (.step b)))
              ((witAutTG (G := G) D A0 A1 Sw εf).nb cur (.inr (.step b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h3 : ∑ b : G.Block, (if (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inr (.leaf b))
          then (witAutTG (G := G) D A0 A1 Sw εf).g (.inl (r, f)) cur (.inr (.leaf b)) *
            witValTG exV Ww ((witAutTG (G := G) D A0 A1 Sw εf).nq (.inl (r, f)) (.inr (.leaf b)))
              ((witAutTG (G := G) D A0 A1 Sw εf).nb cur (.inr (.leaf b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      rw [h1, h3, zero_add, add_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1
      · rw [ite_eq_left (show (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inr (.link b)) from h),
          ite_eq_left h]
        rfl
      · rw [ite_eq_right (show ¬ (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inl (r, f)) cur (.inr (.link b))
          from h), ite_eq_right h]
    rw [hsteps, hmoves]
    have he : (witAutTG (G := G) D A0 A1 Sw εf).e (.inl (r, f)) = if f then 1 else 0 := rfl
    rw [he]
    have hW := hWw (disp r cur) cur
    show _ ≤ (if f then (1 : ℝ) else 0) + Ww (disp r cur) cur
    linarith
  · -- the excursion: the Bellman inequality of the excursion values
    have hwalk : ∑ b : G.Block, (if (witAutTG (G := G) D A0 A1 Sw εf).allowed (.inr x) cur (.inl b) then
        (witAutTG (G := G) D A0 A1 Sw εf).g (.inr x) cur (.inl b) *
          witValTG exV Ww ((witAutTG (G := G) D A0 A1 Sw εf).nq (.inr x) (.inl b))
            ((witAutTG (G := G) D A0 A1 Sw εf).nb cur (.inl b)) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
    rw [hwalk, zero_add]
    exact hexV x cur

/-! ### The tracked family automaton with a block-dependent mark weight -/

/-- **Tracked family words with a block-dependent mark weight**: the words of `famAutT`, the mark weighing `Mk r mb`
(the root `r` of the current cluster and the block `mb` of the last move). -/
noncomputable def famAutTG (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : G.Block → G.Block → ℝ) :
    WAut G (St4 × Bool × G.Block × G.Block) (G.Move ⊕ Unit) where
  allowed := fun q cur t => match q, t with
    | (x, _, _, _), .inl m => St4.allowed D A0 A1 x cur m
    | (_, false, _, _), .inr _ => True
    | (_, true, _, _), .inr _ => False
  nq := fun q t => match q, t with
    | (x, p, r, _), .inl m => (St4.next x m, p, rootNext r m, m.blk)
    | (x, _, r, mb), .inr _ => (x, true, r, mb)
  nb := fun cur t => match t with
    | .inl m => nextBlk cur m
    | .inr _ => cur
  g := fun q cur t => match q, t with
    | _, .inl m => tg cur m
    | (_, _, r, mb), .inr _ => Mk r mb
  e := fun q => match q with
    | (.B, true, _, _) => 0
    | (_, true, _, _) => 1
    | (_, false, _, _) => 0

theorem famAutTG_gram_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : G.Block → G.Block → ℝ) :
    ∀ (x : St4) (p : Bool) (r mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutTG (G := G) D A0 A1 tg Mk).Gram (x, p, r, mb) cur (ms.map Sum.inl ++ rest) ↔
      st4Gram D A0 A1 x cur ms ∧
        (famAutTG (G := G) D A0 A1 tg Mk).Gram (st4Fin x ms, p, rootFin r ms, mbFin mb ms) (endBlock cur ms) rest
  | x, p, r, mb, cur, [], rest => by simp [st4Gram, st4Fin, rootFin, mbFin, endBlock]
  | x, p, r, mb, cur, m :: ms, rest => by
    rw [List.map_cons, List.cons_append, WAut.Gram, st4Gram, endBlock_cons]
    have ih := famAutTG_gram_inl D A0 A1 tg Mk (St4.next x m) p (rootNext r m) m.blk (nextBlk cur m) ms rest
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.1 h2).1⟩, (ih.1 h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.2 ⟨h2, h3⟩⟩⟩

theorem famAutTG_wt_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : G.Block → G.Block → ℝ) :
    ∀ (x : St4) (p : Bool) (r mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutTG (G := G) D A0 A1 tg Mk).wt (x, p, r, mb) cur (ms.map Sum.inl ++ rest) =
      gwt tg cur ms *
        (famAutTG (G := G) D A0 A1 tg Mk).wt (st4Fin x ms, p, rootFin r ms, mbFin mb ms) (endBlock cur ms) rest
  | x, p, r, mb, cur, [], rest => by simp [gwt, st4Fin, rootFin, mbFin, endBlock]
  | x, p, r, mb, cur, m :: ms, rest => by
    have ih := famAutTG_wt_inl D A0 A1 tg Mk (St4.next x m) p (rootNext r m) m.blk (nextBlk cur m) ms rest
    rw [List.map_cons, List.cons_append, endBlock_cons]
    show tg cur m * (famAutTG (G := G) D A0 A1 tg Mk).wt (St4.next x m, p, rootNext r m, m.blk) (nextBlk cur m)
        (ms.map Sum.inl ++ rest) =
      tg cur m * gwt tg (nextBlk cur m) ms *
        (famAutTG (G := G) D A0 A1 tg Mk).wt (st4Fin (St4.next x m) ms, p, rootFin (rootNext r m) ms,
          mbFin m.blk ms) (endBlock (nextBlk cur m) ms) rest
    rw [ih]
    ring

/-- **A marked route word** from a root `cur` (state `(B, false, cur, cur)`) is a tracked family word; its weight is
the route word's weight times the mark weight `Mk r mb` at the root `r` and the block `mb` read before the mark. -/
theorem famAutTG_markAt (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : G.Block → G.Block → ℝ) (cur : G.Block)
    (ms : List G.Move) (p : ℕ) (hg : st4Gram D A0 A1 .B cur ms) (hfin : st4Fin .B ms ≠ .B) :
    (famAutTG (G := G) D A0 A1 tg Mk).Gram (.B, false, cur, cur) cur (markAt ms p) ∧
      (famAutTG (G := G) D A0 A1 tg Mk).wt (.B, false, cur, cur) cur (markAt ms p) =
        gwt tg cur ms * Mk (rootFin cur (ms.take p)) (mbFin cur (ms.take p)) := by
  have hsplit : ms = ms.take p ++ ms.drop p := (List.take_append_drop p ms).symm
  rw [hsplit] at hg hfin
  rw [st4Gram_append] at hg
  rw [st4Fin_append] at hfin
  set x := st4Fin .B (ms.take p) with hx
  set r := rootFin cur (ms.take p) with hr
  set mb := mbFin cur (ms.take p) with hmb
  have hend : (famAutTG (G := G) D A0 A1 tg Mk).wt (st4Fin x (ms.drop p), true, rootFin r (ms.drop p),
      mbFin mb (ms.drop p)) (endBlock (endBlock cur (ms.take p)) (ms.drop p)) [] = 1 := by
    show (famAutTG (G := G) D A0 A1 tg Mk).e (st4Fin x (ms.drop p), true, rootFin r (ms.drop p),
      mbFin mb (ms.drop p)) = 1
    revert hfin
    cases st4Fin x (ms.drop p) <;> intro hfin <;> first | exact absurd rfl hfin | rfl
  refine ⟨?_, ?_⟩
  · unfold markAt
    rw [famAutTG_gram_inl]
    refine ⟨hg.1, ?_⟩
    refine ⟨trivial, ?_⟩
    have := (famAutTG_gram_inl D A0 A1 tg Mk x true r mb (endBlock cur (ms.take p)) (ms.drop p) []).2
      ⟨hg.2, trivial⟩
    rw [List.append_nil] at this
    exact this
  · unfold markAt
    rw [famAutTG_wt_inl]
    show gwt tg cur (ms.take p) * (Mk r mb * (famAutTG (G := G) D A0 A1 tg Mk).wt (x, true, r, mb)
      (endBlock cur (ms.take p)) ((ms.drop p).map Sum.inl)) = _
    have h2 := famAutTG_wt_inl D A0 A1 tg Mk x true r mb (endBlock cur (ms.take p)) (ms.drop p) []
    rw [List.append_nil] at h2
    rw [h2, hend]
    conv_rhs => rw [hsplit, gwt_append]
    ring

theorem famAutTG_e_nonneg (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : G.Block → G.Block → ℝ)
    (q : St4 × Bool × G.Block × G.Block) : 0 ≤ (famAutTG (G := G) D A0 A1 tg Mk).e q := by
  obtain ⟨x, p, r, mb⟩ := q
  cases x <;> cases p <;> norm_num [famAutTG]

/-- Bellman values of `famAutTG`: `P x cur` after the mark; `Mk r mb · P x cur + R x r cur` before it (mark now, or
move on). -/
noncomputable def famValTG (Mk : G.Block → G.Block → ℝ) (P : St4 → G.Block → ℝ) (R : St4 → G.Block → G.Block → ℝ) :
    St4 × Bool × G.Block × G.Block → G.Block → ℝ
  | (x, true, _, _), cur => P x cur
  | (x, false, r, mb), cur => Mk r mb * P x cur + R x r cur

/-- **The tracked family factor with per-block weights**: from after-mark values `P` and before-mark move values `R`
(which may depend on the root of the current cluster) that satisfy their one-move inequalities at every block,
tracked family words weigh at most `famValTG`. -/
theorem famAutTG_le {D A0 A1 : ℕ} {tg : G.Block → G.Move → ℝ} {Mk : G.Block → G.Block → ℝ}
    (hg : ∀ cur m, 0 ≤ tg cur m) (hMk : ∀ r b, 0 ≤ Mk r b) (P : St4 → G.Block → ℝ)
    (R : St4 → G.Block → G.Block → ℝ) (hP0 : ∀ x cur, 0 ≤ P x cur) (hR0 : ∀ x r cur, 0 ≤ R x r cur)
    (hP : ∀ (x : St4) (cur : G.Block), (if x = .B then (0 : ℝ) else 1) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then tg cur m * P (St4.next x m) (nextBlk cur m) else 0) ≤
        P x cur)
    (hR : ∀ (x : St4) (r cur : G.Block),
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then
        tg cur m * (Mk (rootNext r m) m.blk * P (St4.next x m) (nextBlk cur m) +
          R (St4.next x m) (rootNext r m) (nextBlk cur m)) else 0) ≤ R x r cur) :
    ∀ (N : ℕ) (q : St4 × Bool × G.Block × G.Block) (cur : G.Block),
      (famAutTG (G := G) D A0 A1 tg Mk).V N q cur ≤ famValTG Mk P R q cur := by
  have hv0 : ∀ q cur, 0 ≤ famValTG (G := G) Mk P R q cur := by
    rintro ⟨x, p, r, mb⟩ cur
    cases p
    · exact add_nonneg (mul_nonneg (hMk _ _) (hP0 _ _)) (hR0 _ _ _)
    · exact hP0 _ _
  refine WAut.V_le_blk _ (fun q cur t => ?_) (famValTG Mk P R) (fun q cur => ?_) hv0
  · obtain ⟨x, p, r, mb⟩ := q
    rcases t with m | u
    · exact hg cur m
    · exact hMk r mb
  · obtain ⟨x, p, r, mb⟩ := q
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    cases p with
    | true =>
      have hinl : (∑ m : G.Move, if (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, true, r, mb) cur (Sum.inl m)
          then (famAutTG (G := G) D A0 A1 tg Mk).g (x, true, r, mb) cur (Sum.inl m) *
            famValTG Mk P R ((famAutTG (G := G) D A0 A1 tg Mk).nq (x, true, r, mb) (Sum.inl m))
              ((famAutTG (G := G) D A0 A1 tg Mk).nb cur (Sum.inl m)) else 0) =
          ∑ m : G.Move, if St4.allowed D A0 A1 x cur m then tg cur m * P (St4.next x m) (nextBlk cur m) else 0 :=
        rfl
      have hinr : (if (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, true, r, mb) cur (Sum.inr default) then
          (famAutTG (G := G) D A0 A1 tg Mk).g (x, true, r, mb) cur (Sum.inr default) *
            famValTG Mk P R ((famAutTG (G := G) D A0 A1 tg Mk).nq (x, true, r, mb) (Sum.inr default))
              ((famAutTG (G := G) D A0 A1 tg Mk).nb cur (Sum.inr default)) else 0) = 0 :=
        ite_eq_right (show ¬ (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, true, r, mb) cur (Sum.inr default) from
          fun h => h)
      have he : (famAutTG (G := G) D A0 A1 tg Mk).e (x, true, r, mb) = if x = .B then 0 else 1 := by
        cases x <;> rfl
      rw [hinl, hinr, he, add_zero]
      exact hP x cur
    | false =>
      have hinl : (∑ m : G.Move, if (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, false, r, mb) cur (Sum.inl m)
          then (famAutTG (G := G) D A0 A1 tg Mk).g (x, false, r, mb) cur (Sum.inl m) *
            famValTG Mk P R ((famAutTG (G := G) D A0 A1 tg Mk).nq (x, false, r, mb) (Sum.inl m))
              ((famAutTG (G := G) D A0 A1 tg Mk).nb cur (Sum.inl m)) else 0) =
          ∑ m : G.Move, if St4.allowed D A0 A1 x cur m then
            tg cur m * (Mk (rootNext r m) m.blk * P (St4.next x m) (nextBlk cur m) +
              R (St4.next x m) (rootNext r m) (nextBlk cur m)) else 0 :=
        rfl
      have hinr : (if (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, false, r, mb) cur (Sum.inr default) then
          (famAutTG (G := G) D A0 A1 tg Mk).g (x, false, r, mb) cur (Sum.inr default) *
            famValTG Mk P R ((famAutTG (G := G) D A0 A1 tg Mk).nq (x, false, r, mb) (Sum.inr default))
              ((famAutTG (G := G) D A0 A1 tg Mk).nb cur (Sum.inr default)) else 0) = Mk r mb * P x cur :=
        ite_eq_left (show (famAutTG (G := G) D A0 A1 tg Mk).allowed (x, false, r, mb) cur (Sum.inr default) from
          trivial)
      have he : (famAutTG (G := G) D A0 A1 tg Mk).e (x, false, r, mb) = 0 := by
        cases x <;> rfl
      rw [hinl, hinr, he, zero_add]
      have h := hR x r cur
      show _ ≤ Mk r mb * P x cur + R x r cur
      linarith

/-! ### The family bound with per-block levels, tracked -/

/-- The mark weight of a tracked witness at the root `r` and branch block `mb`: the value of the walk state
`(r, Sw ≤ |mb - r|∞)` at `mb`. -/
noncomputable def wmarkG (Sw : ℕ) (Ww : ℤ × ℤ → G.Block → ℝ) (r mb : G.Block) : ℝ :=
  (if Sw ≤ linf (disp r mb) then 1 else 0) + Ww (disp r mb) mb

theorem wmarkG_nonneg (Sw : ℕ) {Ww : ℤ × ℤ → G.Block → ℝ} (hWw0 : ∀ u b, 0 ≤ Ww u b) (r mb : G.Block) :
    0 ≤ wmarkG Sw Ww r mb :=
  add_nonneg (by split_ifs <;> norm_num) (hWw0 _ _)

/-- **The tracked family bound with per-block levels** (each counted block at its own level `εf`): over a
finite set of valid family units from a root `r0` on which the encoding `famEnc` is injective, the weights
`Π_{counted blocks but the root} εf · e^{μ |r0 - exit|_1 + s (exit_y - r0_y)}` sum to at most `F0`, given the tracked
witness factor (`witAutTG` against `witValTG exV Ww`) and the tracked family factor `F0` from the root (`famAutTG`
with the mark weight `wmarkG Sw Ww`). -/
theorem fam_boundTG {a0 a1 : ℕ} {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) {μ s : ℝ} (hμ : 0 ≤ μ)
    (hSw : G.D - 1 + a0 < a1 + 2 - G.D) {exV : St4 → G.Block → ℝ} {Ww : ℤ × ℤ → G.Block → ℝ}
    (hWw0 : ∀ u b, 0 ≤ Ww u b)
    (hwit : ∀ (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block),
      (witAutTG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) εf).V N q cur ≤ witValTG exV Ww q cur)
    (r0 : G.Block) {F0 : ℝ}
    (hfam : ∀ N : ℕ, (famAutTG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s)
      (wmarkG (a1 + 2 - G.D) Ww)).V N (.B, false, r0, r0) r0 ≤ F0)
    (F : Finset (G.CRoute × G.Wit))
    (hF : ∀ f ∈ F, f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) ∧
      f.2.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) f.1)
    (hinj : Set.InjOn famEnc (F : Set (G.CRoute × G.Wit))) :
    ∑ f ∈ F, ((f.1.blocks ++ f.2.blocks).tail.map εf).prod *
      Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤ F0 := by
  set mw : G.CRoute × G.Wit → List (G.Move ⊕ Unit) := fun f => markAt f.1.word (markPos f.1 f.2) with hmw
  set FA := famAutTG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s) (wmarkG (a1 + 2 - G.D) Ww) with hFA
  set WA := witAutT (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) 0 with hWA
  -- the facts of one family unit
  have hunit : ∀ f ∈ F,
      FA.Gram (.B, false, r0, r0) r0 (mw f) ∧
      FA.wt (.B, false, r0, r0) r0 (mw f) = gwt (t2gG εf μ s) r0 f.1.word *
        wmarkG (a1 + 2 - G.D) Ww (rootFin r0 (splitMark (mw f)).1) (markBlock r0 (splitMark (mw f)).1) ∧
      f.1.word = (splitMark (mw f)).1 ++ (splitMark (mw f)).2 ∧
      endBlock r0 f.1.word = f.1.last ∧
      WA.Gram (.inl (rootFin r0 (splitMark (mw f)).1, decide (a1 + 2 - G.D ≤
          G.blockDist (rootFin r0 (splitMark (mw f)).1) (markBlock r0 (splitMark (mw f)).1))))
        (markBlock r0 (splitMark (mw f)).1) (witWord f.2) ∧
      WA.e (WA.fq (.inl (rootFin r0 (splitMark (mw f)).1, decide (a1 + 2 - G.D ≤
          G.blockDist (rootFin r0 (splitMark (mw f)).1) (markBlock r0 (splitMark (mw f)).1)))) (witWord f.2)) = 1 := by
    intro f hf
    obtain ⟨cr, wt⟩ := f
    obtain ⟨hr0, hok, hwok⟩ : cr.r 0 = r0 ∧ cr.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) ∧
        wt.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) cr := hF (cr, wt) hf
    obtain ⟨hg, hfin, hend⟩ := word_run hok
    rw [hr0] at hg hend
    have hsp : splitMark (mw (cr, wt)) = (cr.word.take (markPos cr wt), cr.word.drop (markPos cr wt)) :=
      splitMark_markAt _ _
    obtain ⟨hgram, hwt⟩ := famAutTG_markAt G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s)
      (wmarkG (a1 + 2 - G.D) Ww) r0 cr.word (markPos cr wt) hg hfin
    rw [hsp]
    -- the mark: cluster, offset, root and branch block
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
    obtain ⟨hk, hmb, -, -⟩ := mark_run hok hj hbr0 hbr1
    have htake : cr.word.take (markPos cr wt) = cr.preW wt.jx ++ (cr.segW wt.jx).take (markOff cr wt.jx wt.xb) :=
      take_markPos hj hk
    have hroot : rootFin r0 (cr.word.take (markPos cr wt)) = cr.r wt.jx := by
      rw [← hr0]
      exact rootFin_markPos hj hk
    have hxb : markBlock r0 (cr.word.take (markPos cr wt)) = wt.xb := by
      rw [htake, ← hr0]
      exact hmb
    refine ⟨hgram, ?_, (List.take_append_drop _ _).symm, hend, ?_⟩
    · rw [hwt, mbFin_eq_markBlock]
    · rw [hroot, hxb]
      exact wit_runT hSw hwok 0
  -- the weight of a unit against its route word and witness word
  have hW : ∀ f ∈ F, ((f.1.blocks ++ f.2.blocks).tail.map εf).prod *
      Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
      gwt (t2gG εf μ s) r0 f.1.word * ((witWord f.2).map fun t => εf (witBlk t)).prod := by
    intro f hf
    have hend := (hunit f hf).2.2.2.1
    have htail : (f.1.blocks ++ f.2.blocks).tail = f.1.word.map Move.blk ++ (witWord f.2).map witBlk := by
      rw [blocks_eq, witWord_blocks]
      rfl
    rw [htail, List.map_append, List.prod_append, List.map_map, List.map_map, gwt_t2gG, hend]
    have hb : (bl1 r0 f.1.last : ℝ) ≤ (rnorm r0 f.1.word : ℝ) := by
      have := bdl1_le_rnorm r0 f.1.word
      rw [hend] at this
      exact_mod_cast this
    have hmul : μ * (bl1 r0 f.1.last : ℝ) ≤ μ * (rnorm r0 f.1.word : ℝ) := mul_le_mul_of_nonneg_left hb hμ
    have hexp : Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
        Real.exp (μ * (rnorm r0 f.1.word : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
      Real.exp_le_exp.2 (by linarith)
    have hp1 : (0 : ℝ) ≤ (f.1.word.map (εf ∘ Move.blk)).prod := prod_map_nonneg (fun m => hε _) _
    have hp2 : (0 : ℝ) ≤ ((witWord f.2).map (εf ∘ witBlk)).prod := prod_map_nonneg (fun t => hε _) _
    calc (f.1.word.map (εf ∘ Move.blk)).prod * ((witWord f.2).map (εf ∘ witBlk)).prod *
          Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val))
        ≤ (f.1.word.map (εf ∘ Move.blk)).prod * ((witWord f.2).map (εf ∘ witBlk)).prod *
          Real.exp (μ * (rnorm r0 f.1.word : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hp1 hp2)
      _ = _ := by
          simp only [Function.comp_def]
          ring
  refine (Finset.sum_le_sum hW).trans ?_
  -- group the units by their marked word
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image mw) (g := mw)
    (fun f hf => Finset.mem_image_of_mem mw hf)]
  have hfib : ∀ m ∈ F.image mw, ∑ f ∈ F with mw f = m,
      gwt (t2gG εf μ s) r0 f.1.word * ((witWord f.2).map fun t => εf (witBlk t)).prod ≤
      FA.wt (.B, false, r0, r0) r0 m := by
    intro m hm
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨-, hwt0, hword0, -, -, -⟩ := hunit f0 hf0
    have hword : ∀ f ∈ F.filter (fun f => mw f = mw f0), f.1.word = f0.1.word := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      rw [(hunit f hfm.1).2.2.1, hfm.2, ← hword0]
    -- the witness words of the fiber
    set rr := rootFin r0 (splitMark (mw f0)).1 with hrr
    set b0 := markBlock r0 (splitMark (mw f0)).1 with hb0
    set q0 : (G.Block × Bool) ⊕ St4 := .inl (rr, decide (a1 + 2 - G.D ≤ G.blockDist rr b0)) with hq0
    set M := witAutTG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) εf with hM
    have hwt : ∀ f ∈ F.filter (fun f => mw f = mw f0),
        ((witWord f.2).map fun t => εf (witBlk t)).prod = M.wt q0 b0 (witWord f.2) := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      have he := (hunit f hfm.1).2.2.2.2.2
      rw [hfm.2] at he
      rw [hM, witAutTG_wt, witAutTG_fq _ _ _ _ _ 0, witAutTG_e _ _ _ _ _ 0, he, mul_one]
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
    have hwfib : ∑ f ∈ F with mw f = mw f0, ((witWord f.2).map fun t => εf (witBlk t)).prod ≤
        wmarkG (a1 + 2 - G.D) Ww rr b0 := by
      rw [Finset.sum_congr rfl hwt, ← Finset.sum_image hinjw]
      refine (WAut.sum_wt_le M (fun _ _ _ => hε _) (witAutTG_e_nonneg _ _ _ _ _)
        (((F.filter (fun f => mw f = mw f0)).image (fun f : G.CRoute × G.Wit => witWord f.2)).sup List.length)
        q0 b0 _ ?_).trans ?_
      · intro u hu
        obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_filter] at hfm
        have hgw := (hunit f hfm.1).2.2.2.2.1
        rw [hfm.2] at hgw
        exact ⟨(witAutTG_gram _ _ _ _ _ 0 _ _ _).2 hgw, Finset.le_sup (f := List.length) hu⟩
      · refine (hwit _ q0 b0).trans (le_of_eq ?_)
        show (if decide (a1 + 2 - G.D ≤ G.blockDist rr b0) = true then (1 : ℝ) else 0) + Ww (disp rr b0) b0 = _
        simp only [wmarkG, decide_eq_true_eq, blockDist_eq_linf]
    rw [hwt0]
    calc ∑ f ∈ F with mw f = mw f0, gwt (t2gG εf μ s) r0 f.1.word * ((witWord f.2).map fun t => εf (witBlk t)).prod
        = gwt (t2gG εf μ s) r0 f0.1.word *
            ∑ f ∈ F with mw f = mw f0, ((witWord f.2).map fun t => εf (witBlk t)).prod := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hfm => ?_
          rw [hword f hfm]
      _ ≤ gwt (t2gG εf μ s) r0 f0.1.word * wmarkG (a1 + 2 - G.D) Ww rr b0 :=
          mul_le_mul_of_nonneg_left hwfib (gwt_nonneg (t2gG_nonneg hε _ _) _ _)
  refine (Finset.sum_le_sum hfib).trans ?_
  -- the tracked family automaton
  refine (WAut.sum_wt_le FA (fun q cur t => ?_) (famAutTG_e_nonneg _ _ _ _ _) ((F.image mw).sup List.length)
    (.B, false, r0, r0) r0 (F.image mw) ?_).trans (hfam _)
  · obtain ⟨x, p, r, mb⟩ := q
    rcases t with m | u
    · exact t2gG_nonneg hε _ _ _ _
    · exact wmarkG_nonneg _ hWw0 _ _
  · intro m hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨(hunit f hf).1, Finset.le_sup (f := List.length) hm⟩

end S3Geom

end QECML
