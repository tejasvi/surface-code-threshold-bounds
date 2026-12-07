import QECML.TwoD.T2TrackFam

/-!
# Per-block bad-block levels: column sums and column-indexed automata

For certificates whose edge columns are certified at a larger level than the bulk, every counted block pays the level
of its own column: `κ εb` in the three block columns at each side of the code, `εb` in the bulk (`epsC`). One-move
sums then depend on the column of the current block, and moves that leave the code are dropped.

* `epsC`, `epsB`: the level of a column and of a block.
* `colSum`, `sum_offsets_col`: one-move sums of `w (b - cur) · f (column of b)` by column offsets, keeping only the
  columns inside the code.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-! ### Per-column levels and column sums -/

/-- The level of block column `x` of a code with `n` block columns: `κ εb` in the three columns at each side, `εb`
in the bulk. -/
noncomputable def epsC (n : ℕ) (κ εb : ℝ) (x : ℤ) : ℝ := if x < 3 ∨ (n : ℤ) ≤ x + 3 then κ * εb else εb

/-- The level of a block. -/
noncomputable def epsB (G : S3Geom) (κ εb : ℝ) (b : G.Block) : ℝ := epsC G.nx κ εb (b.1.val : ℤ)

theorem epsC_nonneg {n : ℕ} {κ εb : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ εb) (x : ℤ) : 0 ≤ epsC n κ εb x := by
  unfold epsC
  split_ifs
  · exact mul_nonneg hκ hε
  · exact hε

/-- The column sums of an offset weight over the offsets of `offBox D A`. -/
noncomputable def colSum (D A : ℕ) (w : ℤ × ℤ → ℝ) (dx : ℤ) : ℝ :=
  ∑ v ∈ (offBox D A).filter (fun v => v.1 = dx), w v

/-- **One-move sums by columns**: over the blocks `b` at offset `D ≤ |b - cur|∞ ≤ A`, the sum of
`w (b - cur) · f (column of b)` is at most the sum, over the column offsets `dx` that stay in the code, of
`colSum w dx · f (column of cur + dx)`. -/
theorem sum_offsets_col (D A : ℕ) (w : ℤ × ℤ → ℝ) (hw : ∀ v, 0 ≤ w v) (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), w (disp cur b) * f (b.1.val : ℤ) ≤
      ∑ dx ∈ Finset.Icc (-(A : ℤ)) A, if 0 ≤ (cur.1.val : ℤ) + dx ∧ (cur.1.val : ℤ) + dx < G.nx then
        colSum D A w dx * f ((cur.1.val : ℤ) + dx) else 0 := by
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
  have hterm : ∀ b ∈ S, w (disp cur b) * f (b.1.val : ℤ) =
      (fun v : ℤ × ℤ => w v * f ((cur.1.val : ℤ) + v.1)) (disp cur b) := by
    intro b _
    simp only [disp]
    congr 2
    ring
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := fun v : ℤ × ℤ => w v * f ((cur.1.val : ℤ) + v.1)) hinj]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => mul_nonneg (hw v) (hf _)).trans (le_of_eq ?_)
  rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := Finset.Icc (-(A : ℤ)) A) (g := fun v => v.1) ?_]
  · refine Finset.sum_congr rfl fun dx _ => ?_
    by_cases hin : 0 ≤ (cur.1.val : ℤ) + dx ∧ (cur.1.val : ℤ) + dx < G.nx
    · rw [ite_eq_left hin, colSum, Finset.sum_mul]
      have hset : P.filter (fun v => v.1 = dx) = (offBox D A).filter (fun v => v.1 = dx) := by
        ext v
        simp only [hP, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h3⟩
          exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩
          exact ⟨⟨h1, by rw [h3]; exact hin⟩, h3⟩
      rw [hset]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_filter] at hv
      rw [hv.2]
    · rw [ite_eq_right hin]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [hP, Finset.mem_filter] at hv
      exact absurd (by rw [← hv.2]; exact hv.1.2) hin
  · intro v hv
    simp only [hP, offBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv ⊢
    exact hv.1.1.1

/-! ### The witness automaton with per-block weights -/

/-- **Witness words with per-block weights**: the words of `witAut`, each token weighted by the level `εf` of its
block. -/
noncomputable def witAutG (D A0 A1 c : ℕ) (εf : G.Block → ℝ) : WAut G (ℕ ⊕ St4) (G.Block ⊕ G.Move) :=
  { witAut D A0 A1 c 0 with g := fun _ _ t => εf (witBlk t) }

theorem witAutG_gram (D A0 A1 c : ℕ) (εf : G.Block → ℝ) (ε : ℝ) : ∀ (q : ℕ ⊕ St4) (cur : G.Block)
    (w : List (G.Block ⊕ G.Move)),
    (witAutG (G := G) D A0 A1 c εf).Gram q cur w ↔ (witAut (G := G) D A0 A1 c ε).Gram q cur w
  | _, _, [] => Iff.rfl
  | _, _, _ :: ts => and_congr Iff.rfl (witAutG_gram D A0 A1 c εf ε _ _ ts)

theorem witAutG_fq (D A0 A1 c : ℕ) (εf : G.Block → ℝ) (ε : ℝ) : ∀ (q : ℕ ⊕ St4) (w : List (G.Block ⊕ G.Move)),
    (witAutG (G := G) D A0 A1 c εf).fq q w = (witAut (G := G) D A0 A1 c ε).fq q w
  | _, [] => rfl
  | _, _ :: ts => witAutG_fq D A0 A1 c εf ε _ ts

theorem witAutG_e (D A0 A1 c : ℕ) (εf : G.Block → ℝ) (ε : ℝ) (q : ℕ ⊕ St4) :
    (witAutG (G := G) D A0 A1 c εf).e q = (witAut (G := G) D A0 A1 c ε).e q := rfl

/-- The weight of a word of `witAutG`: the product of its blocks' levels times the end weight. -/
theorem witAutG_wt (D A0 A1 c : ℕ) (εf : G.Block → ℝ) : ∀ (q : ℕ ⊕ St4) (cur : G.Block)
    (w : List (G.Block ⊕ G.Move)),
    (witAutG (G := G) D A0 A1 c εf).wt q cur w =
      (w.map (fun t => εf (witBlk t))).prod * (witAutG (G := G) D A0 A1 c εf).e
        ((witAutG (G := G) D A0 A1 c εf).fq q w)
  | q, _, [] => by simp [WAut.wt, WAut.fq]
  | q, cur, t :: ts => by
    rw [WAut.wt, witAutG_wt D A0 A1 c εf _ _ ts]
    simp only [WAut.fq, List.map_cons, List.prod_cons]
    show εf (witBlk t) * _ = _
    ring

/-- Bellman values of the column-indexed witness automaton: `Wv k cur` in the walk state `inl k`, `Xv x cur` in the
excursion state `inr x`. -/
noncomputable def witValG (Wv : ℕ → G.Block → ℝ) (Xv : St4 → G.Block → ℝ) : ℕ ⊕ St4 → G.Block → ℝ
  | .inl k, cur => Wv k cur
  | .inr x, cur => Xv x cur

/-- **The witness factor with per-block weights**: from walk values `Wv` and excursion values `Xv` that satisfy their
Bellman inequalities at every block (steps in `S0` to `inl (min (k + 1) c)`, links in `S1` to an excursion root,
excursion moves by `St4`), witness words weigh at most `witValG`. -/
theorem witAutG_le {D A0 A1 c : ℕ} {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) (Wv : ℕ → G.Block → ℝ)
    (Xv : St4 → G.Block → ℝ) (hW0 : ∀ k cur, 0 ≤ Wv k cur) (hX0 : ∀ x cur, 0 ≤ Xv x cur)
    (hW : ∀ (k : ℕ) (cur : G.Block), (if c ≤ k then (1 : ℝ) else 0) +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), εf b * Wv (min (k + 1) c) b +
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), εf b * Xv .B b ≤ Wv k cur)
    (hX : ∀ (x : St4) (cur : G.Block), (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then εf m.blk * Xv (St4.next x m) (nextBlk cur m) else 0) ≤
        Xv x cur) :
    ∀ (N : ℕ) (q : ℕ ⊕ St4) (cur : G.Block), (witAutG (G := G) D A0 A1 c εf).V N q cur ≤ witValG Wv Xv q cur := by
  have hval0 : ∀ q cur, 0 ≤ witValG (G := G) Wv Xv q cur := by
    intro q cur
    rcases q with k | x
    · exact hW0 k cur
    · exact hX0 x cur
  refine WAut.V_le_blk _ (fun _ _ t => hε _) (witValG Wv Xv) (fun q cur => ?_) hval0
  rw [Fintype.sum_sum_type]
  rcases q with k | x
  · have hsteps : ∑ b : G.Block, (if (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inl b) then
        (witAutG (G := G) D A0 A1 c εf).g (.inl k) cur (.inl b) *
          witValG Wv Xv ((witAutG (G := G) D A0 A1 c εf).nq (.inl k) (.inl b))
            ((witAutG (G := G) D A0 A1 c εf).nb cur (.inl b)) else 0) =
        ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), εf b * Wv (min (k + 1) c) b := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0
      · rw [ite_eq_left (show (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inl b) from h), ite_eq_left h]
        rfl
      · rw [ite_eq_right (show ¬ (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inl b) from h),
          ite_eq_right h]
    have hmoves : ∑ m : G.Move, (if (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inr m) then
        (witAutG (G := G) D A0 A1 c εf).g (.inl k) cur (.inr m) *
          witValG Wv Xv ((witAutG (G := G) D A0 A1 c εf).nq (.inl k) (.inr m))
            ((witAutG (G := G) D A0 A1 c εf).nb cur (.inr m)) else 0) =
        ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), εf b * Xv .B b := by
      rw [sum_move]
      have h1 : ∑ b : G.Block, (if (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inr (.step b)) then
          (witAutG (G := G) D A0 A1 c εf).g (.inl k) cur (.inr (.step b)) *
            witValG Wv Xv ((witAutG (G := G) D A0 A1 c εf).nq (.inl k) (.inr (.step b)))
              ((witAutG (G := G) D A0 A1 c εf).nb cur (.inr (.step b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h3 : ∑ b : G.Block, (if (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inr (.leaf b)) then
          (witAutG (G := G) D A0 A1 c εf).g (.inl k) cur (.inr (.leaf b)) *
            witValG Wv Xv ((witAutG (G := G) D A0 A1 c εf).nq (.inl k) (.inr (.leaf b)))
              ((witAutG (G := G) D A0 A1 c εf).nb cur (.inr (.leaf b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      rw [h1, h3, zero_add, add_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1
      · rw [ite_eq_left (show (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inr (.link b)) from h),
          ite_eq_left h]
        rfl
      · rw [ite_eq_right (show ¬ (witAutG (G := G) D A0 A1 c εf).allowed (.inl k) cur (.inr (.link b)) from h),
          ite_eq_right h]
    rw [hsteps, hmoves]
    have he : (witAutG (G := G) D A0 A1 c εf).e (.inl k) = if c ≤ k then 1 else 0 := rfl
    rw [he]
    have h := hW k cur
    show _ ≤ Wv k cur
    linarith
  · have hwalk : ∑ b : G.Block, (if (witAutG (G := G) D A0 A1 c εf).allowed (.inr x) cur (.inl b) then
        (witAutG (G := G) D A0 A1 c εf).g (.inr x) cur (.inl b) *
          witValG Wv Xv ((witAutG (G := G) D A0 A1 c εf).nq (.inr x) (.inl b))
            ((witAutG (G := G) D A0 A1 c εf).nb cur (.inl b)) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
    rw [hwalk, zero_add]
    exact hX x cur

/-! ### The family automaton with per-block weights -/

/-- **Family words with a block-dependent mark weight**: the words of `famAut`, with the block `mb` of the last move
in the state (the branch block of a witness marked now: the current block, or the leaf just read). Moves weigh `tg`;
the mark weighs `Mk x mb` in the grammar state `x`. -/
noncomputable def famAutG (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : St4 → G.Block → ℝ) :
    WAut G (St4 × Bool × G.Block) (G.Move ⊕ Unit) where
  allowed := fun q cur t => match q, t with
    | (x, _, _), .inl m => St4.allowed D A0 A1 x cur m
    | (_, false, _), .inr _ => True
    | (_, true, _), .inr _ => False
  nq := fun q t => match q, t with
    | (x, p, _), .inl m => (St4.next x m, p, m.blk)
    | (x, _, mb), .inr _ => (x, true, mb)
  nb := fun cur t => match t with
    | .inl m => nextBlk cur m
    | .inr _ => cur
  g := fun q cur t => match q, t with
    | _, .inl m => tg cur m
    | (x, _, mb), .inr _ => Mk x mb
  e := fun q => match q with
    | (.B, true, _) => 0
    | (_, true, _) => 1
    | (_, false, _) => 0

theorem famAutG_gram_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : St4 → G.Block → ℝ) :
    ∀ (x : St4) (p : Bool) (mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutG (G := G) D A0 A1 tg Mk).Gram (x, p, mb) cur (ms.map Sum.inl ++ rest) ↔
      st4Gram D A0 A1 x cur ms ∧
        (famAutG (G := G) D A0 A1 tg Mk).Gram (st4Fin x ms, p, mbFin mb ms) (endBlock cur ms) rest
  | x, p, mb, cur, [], rest => by simp [st4Gram, st4Fin, mbFin, endBlock]
  | x, p, mb, cur, m :: ms, rest => by
    rw [List.map_cons, List.cons_append, WAut.Gram, st4Gram, endBlock_cons]
    have ih := famAutG_gram_inl D A0 A1 tg Mk (St4.next x m) p m.blk (nextBlk cur m) ms rest
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.1 h2).1⟩, (ih.1 h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.2 ⟨h2, h3⟩⟩⟩

theorem famAutG_wt_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : St4 → G.Block → ℝ) :
    ∀ (x : St4) (p : Bool) (mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutG (G := G) D A0 A1 tg Mk).wt (x, p, mb) cur (ms.map Sum.inl ++ rest) =
      gwt tg cur ms * (famAutG (G := G) D A0 A1 tg Mk).wt (st4Fin x ms, p, mbFin mb ms) (endBlock cur ms) rest
  | x, p, mb, cur, [], rest => by simp [gwt, st4Fin, mbFin, endBlock]
  | x, p, mb, cur, m :: ms, rest => by
    have ih := famAutG_wt_inl D A0 A1 tg Mk (St4.next x m) p m.blk (nextBlk cur m) ms rest
    rw [List.map_cons, List.cons_append, endBlock_cons]
    show tg cur m * (famAutG (G := G) D A0 A1 tg Mk).wt (St4.next x m, p, m.blk) (nextBlk cur m)
        (ms.map Sum.inl ++ rest) =
      tg cur m * gwt tg (nextBlk cur m) ms *
        (famAutG (G := G) D A0 A1 tg Mk).wt (st4Fin (St4.next x m) ms, p, mbFin m.blk ms)
          (endBlock (nextBlk cur m) ms) rest
    rw [ih]
    ring

/-- **A marked route word** from a root `cur` (state `(B, false, cur)`) is a family word of `famAutG`; its weight is the
route word's weight times the mark weight `Mk x mb` at the grammar state `x` and the block `mb` read before the mark. -/
theorem famAutG_markAt (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : St4 → G.Block → ℝ) (cur : G.Block)
    (ms : List G.Move) (p : ℕ) (hg : st4Gram D A0 A1 .B cur ms) (hfin : st4Fin .B ms ≠ .B) :
    (famAutG (G := G) D A0 A1 tg Mk).Gram (.B, false, cur) cur (markAt ms p) ∧
      (famAutG (G := G) D A0 A1 tg Mk).wt (.B, false, cur) cur (markAt ms p) =
        gwt tg cur ms * Mk (st4Fin .B (ms.take p)) (mbFin cur (ms.take p)) := by
  have hsplit : ms = ms.take p ++ ms.drop p := (List.take_append_drop p ms).symm
  rw [hsplit] at hg hfin
  rw [st4Gram_append] at hg
  rw [st4Fin_append] at hfin
  set x := st4Fin .B (ms.take p) with hx
  set mb := mbFin cur (ms.take p) with hmb
  have hend : (famAutG (G := G) D A0 A1 tg Mk).wt (st4Fin x (ms.drop p), true, mbFin mb (ms.drop p))
      (endBlock (endBlock cur (ms.take p)) (ms.drop p)) [] = 1 := by
    show (famAutG (G := G) D A0 A1 tg Mk).e (st4Fin x (ms.drop p), true, mbFin mb (ms.drop p)) = 1
    revert hfin
    cases st4Fin x (ms.drop p) <;> intro hfin <;> first | exact absurd rfl hfin | rfl
  refine ⟨?_, ?_⟩
  · unfold markAt
    rw [famAutG_gram_inl]
    refine ⟨hg.1, ?_⟩
    refine ⟨trivial, ?_⟩
    have := (famAutG_gram_inl D A0 A1 tg Mk x true mb (endBlock cur (ms.take p)) (ms.drop p) []).2
      ⟨hg.2, trivial⟩
    rw [List.append_nil] at this
    exact this
  · unfold markAt
    rw [famAutG_wt_inl]
    show gwt tg cur (ms.take p) * (Mk x mb * (famAutG (G := G) D A0 A1 tg Mk).wt (x, true, mb)
      (endBlock cur (ms.take p)) ((ms.drop p).map Sum.inl)) = _
    have h2 := famAutG_wt_inl D A0 A1 tg Mk x true mb (endBlock cur (ms.take p)) (ms.drop p) []
    rw [List.append_nil] at h2
    rw [h2, hend]
    conv_rhs => rw [hsplit, gwt_append]
    ring

/-- Bellman values of `famAutG`: `P x cur` after the mark; `Mk x mb · P x cur + R x cur` before it (mark now, or move
on). -/
noncomputable def famValG (Mk : St4 → G.Block → ℝ) (P R : St4 → G.Block → ℝ) :
    St4 × Bool × G.Block → G.Block → ℝ
  | (x, true, _), cur => P x cur
  | (x, false, mb), cur => Mk x mb * P x cur + R x cur

/-- **The family factor with per-block weights**: from after-mark values `P` and before-mark move values `R` that satisfy
their one-move inequalities at every block, family words weigh at most `famValG`. -/
theorem famAutG_le {D A0 A1 : ℕ} {tg : G.Block → G.Move → ℝ} {Mk : St4 → G.Block → ℝ} (hg : ∀ cur m, 0 ≤ tg cur m)
    (hMk : ∀ x b, 0 ≤ Mk x b) (P R : St4 → G.Block → ℝ) (hP0 : ∀ x cur, 0 ≤ P x cur) (hR0 : ∀ x cur, 0 ≤ R x cur)
    (hP : ∀ (x : St4) (cur : G.Block), (if x = .B then (0 : ℝ) else 1) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then tg cur m * P (St4.next x m) (nextBlk cur m) else 0) ≤
        P x cur)
    (hR : ∀ (x : St4) (cur : G.Block),
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then
        tg cur m * (Mk (St4.next x m) m.blk * P (St4.next x m) (nextBlk cur m) + R (St4.next x m) (nextBlk cur m))
        else 0) ≤ R x cur) :
    ∀ (N : ℕ) (q : St4 × Bool × G.Block) (cur : G.Block),
      (famAutG (G := G) D A0 A1 tg Mk).V N q cur ≤ famValG Mk P R q cur := by
  have hv0 : ∀ q cur, 0 ≤ famValG (G := G) Mk P R q cur := by
    rintro ⟨x, p, mb⟩ cur
    cases p
    · exact add_nonneg (mul_nonneg (hMk _ _) (hP0 _ _)) (hR0 _ _)
    · exact hP0 _ _
  refine WAut.V_le_blk _ (fun q cur t => ?_) (famValG Mk P R) (fun q cur => ?_) hv0
  · obtain ⟨x, p, mb⟩ := q
    rcases t with m | u
    · exact hg cur m
    · exact hMk x mb
  · obtain ⟨x, p, mb⟩ := q
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    cases p with
    | true =>
      have hinl : (∑ m : G.Move, if (famAutG (G := G) D A0 A1 tg Mk).allowed (x, true, mb) cur (Sum.inl m) then
          (famAutG (G := G) D A0 A1 tg Mk).g (x, true, mb) cur (Sum.inl m) *
            famValG Mk P R ((famAutG (G := G) D A0 A1 tg Mk).nq (x, true, mb) (Sum.inl m))
              ((famAutG (G := G) D A0 A1 tg Mk).nb cur (Sum.inl m)) else 0) =
          ∑ m : G.Move, if St4.allowed D A0 A1 x cur m then tg cur m * P (St4.next x m) (nextBlk cur m) else 0 :=
        rfl
      have hinr : (if (famAutG (G := G) D A0 A1 tg Mk).allowed (x, true, mb) cur (Sum.inr default) then
          (famAutG (G := G) D A0 A1 tg Mk).g (x, true, mb) cur (Sum.inr default) *
            famValG Mk P R ((famAutG (G := G) D A0 A1 tg Mk).nq (x, true, mb) (Sum.inr default))
              ((famAutG (G := G) D A0 A1 tg Mk).nb cur (Sum.inr default)) else 0) = 0 :=
        ite_eq_right (show ¬ (famAutG (G := G) D A0 A1 tg Mk).allowed (x, true, mb) cur (Sum.inr default) from
          fun h => h)
      have he : (famAutG (G := G) D A0 A1 tg Mk).e (x, true, mb) = if x = .B then 0 else 1 := by
        cases x <;> rfl
      rw [hinl, hinr, he, add_zero]
      exact hP x cur
    | false =>
      have hinl : (∑ m : G.Move, if (famAutG (G := G) D A0 A1 tg Mk).allowed (x, false, mb) cur (Sum.inl m) then
          (famAutG (G := G) D A0 A1 tg Mk).g (x, false, mb) cur (Sum.inl m) *
            famValG Mk P R ((famAutG (G := G) D A0 A1 tg Mk).nq (x, false, mb) (Sum.inl m))
              ((famAutG (G := G) D A0 A1 tg Mk).nb cur (Sum.inl m)) else 0) =
          ∑ m : G.Move, if St4.allowed D A0 A1 x cur m then
            tg cur m * (Mk (St4.next x m) m.blk * P (St4.next x m) (nextBlk cur m) +
              R (St4.next x m) (nextBlk cur m)) else 0 :=
        rfl
      have hinr : (if (famAutG (G := G) D A0 A1 tg Mk).allowed (x, false, mb) cur (Sum.inr default) then
          (famAutG (G := G) D A0 A1 tg Mk).g (x, false, mb) cur (Sum.inr default) *
            famValG Mk P R ((famAutG (G := G) D A0 A1 tg Mk).nq (x, false, mb) (Sum.inr default))
              ((famAutG (G := G) D A0 A1 tg Mk).nb cur (Sum.inr default)) else 0) = Mk x mb * P x cur :=
        ite_eq_left (show (famAutG (G := G) D A0 A1 tg Mk).allowed (x, false, mb) cur (Sum.inr default) from trivial)
      have he : (famAutG (G := G) D A0 A1 tg Mk).e (x, false, mb) = 0 := by
        cases x <;> rfl
      rw [hinl, hinr, he, zero_add]
      have h := hR x cur
      show _ ≤ Mk x mb * P x cur + R x cur
      linarith

theorem famAutG_e_nonneg (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Mk : St4 → G.Block → ℝ)
    (q : St4 × Bool × G.Block) : 0 ≤ (famAutG (G := G) D A0 A1 tg Mk).e q := by
  obtain ⟨x, p, mb⟩ := q
  cases x <;> cases p <;> norm_num [famAutG]

/-! ### The T2 move weights per block -/

/-- **Per-block T2 move weights**: `εf b · e^{μ |v|_1 + s v_y}` for steps and links to `b`, `εf b` for a leaf `b`. -/
noncomputable def t2gG (εf : G.Block → ℝ) (μ s : ℝ) (cur : G.Block) : G.Move → ℝ
  | .step b => εf b * Real.exp (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ)))
  | .link b => εf b * Real.exp (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ)))
  | .leaf b => εf b

theorem t2gG_nonneg {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) (μ s : ℝ) (cur : G.Block) (m : G.Move) :
    0 ≤ t2gG εf μ s cur m := by
  cases m with
  | step b => exact mul_nonneg (hε b) (Real.exp_pos _).le
  | link b => exact mul_nonneg (hε b) (Real.exp_pos _).le
  | leaf b => exact hε b

/-- The weight of a word under the per-block T2 move weights: the product of its blocks' levels times
`e^{μ · (route norm) + s · (net climb)}`. -/
theorem gwt_t2gG (εf : G.Block → ℝ) (μ s : ℝ) : ∀ (cur : G.Block) (ms : List G.Move),
    gwt (t2gG εf μ s) cur ms = (ms.map fun m => εf m.blk).prod *
      Real.exp (μ * (rnorm cur ms : ℝ) + s * (((endBlock cur ms).2.val : ℝ) - (cur.2.val : ℝ)))
  | cur, [] => by simp [gwt, rnorm, endBlock]
  | cur, .step b :: ms => by
    rw [gwt, gwt_t2gG εf μ s (nextBlk cur (.step b)) ms, endBlock_cons, List.map_cons, List.prod_cons]
    show t2gG εf μ s cur (.step b) * ((ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm b ms : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (b.2.val : ℝ)))) =
      εf b * (ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm cur (.step b :: ms) : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (cur.2.val : ℝ)))
    have hr : (rnorm cur (.step b :: ms) : ℝ) = (bdl1 cur b : ℝ) + (rnorm b ms : ℝ) := by
      simp only [rnorm]
      push_cast
      ring
    rw [hr, show μ * ((bdl1 cur b : ℝ) + (rnorm b ms : ℝ)) + s * (((endBlock b ms).2.val : ℝ) - (cur.2.val : ℝ)) =
        (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ))) +
          (μ * (rnorm b ms : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (b.2.val : ℝ))) by ring,
      Real.exp_add (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ)))]
    show εf b * Real.exp (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ))) * _ = _
    ring
  | cur, .link b :: ms => by
    rw [gwt, gwt_t2gG εf μ s (nextBlk cur (.link b)) ms, endBlock_cons, List.map_cons, List.prod_cons]
    show t2gG εf μ s cur (.link b) * ((ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm b ms : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (b.2.val : ℝ)))) =
      εf b * (ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm cur (.link b :: ms) : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (cur.2.val : ℝ)))
    have hr : (rnorm cur (.link b :: ms) : ℝ) = (bdl1 cur b : ℝ) + (rnorm b ms : ℝ) := by
      simp only [rnorm]
      push_cast
      ring
    rw [hr, show μ * ((bdl1 cur b : ℝ) + (rnorm b ms : ℝ)) + s * (((endBlock b ms).2.val : ℝ) - (cur.2.val : ℝ)) =
        (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ))) +
          (μ * (rnorm b ms : ℝ) + s * (((endBlock b ms).2.val : ℝ) - (b.2.val : ℝ))) by ring,
      Real.exp_add (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ)))]
    show εf b * Real.exp (μ * (bdl1 cur b : ℝ) + s * ((b.2.val : ℝ) - (cur.2.val : ℝ))) * _ = _
    ring
  | cur, .leaf b :: ms => by
    rw [gwt, gwt_t2gG εf μ s (nextBlk cur (.leaf b)) ms, endBlock_cons, List.map_cons, List.prod_cons]
    show εf b * ((ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm cur ms : ℝ) + s * (((endBlock cur ms).2.val : ℝ) - (cur.2.val : ℝ)))) =
      εf b * (ms.map fun m => εf m.blk).prod *
        Real.exp (μ * (rnorm cur (.leaf b :: ms) : ℝ) + s * (((endBlock cur ms).2.val : ℝ) - (cur.2.val : ℝ)))
    have hr : rnorm cur (.leaf b :: ms) = rnorm cur ms := rfl
    rw [hr]
    ring

/-! ### The family bound with per-block levels -/

theorem prod_map_nonneg {α : Type} {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (l : List α) : 0 ≤ (l.map f).prod :=
  List.prod_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hf a

/-- **The family bound with per-block levels** (each counted block at its own level `εf`): over a
finite set of valid family units from a root `r0` on which the encoding `famEnc` is injective, the weights
`Π_{counted blocks but the root} εf · e^{μ |r0 - exit|_1 + s (exit_y - r0_y)}` sum to at most `F0`, given witness
factors `Wc (c_min x)` (witness words of `witAutG` with at least `c_min x` steps, from their branch block) and the family factor `F0`
from the root (`famAutG` with the mark weight `Wc (c_min x) mb`). -/
theorem fam_boundG {a0 a1 : ℕ} {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) {μ s : ℝ} (hμ : 0 ≤ μ)
    (hSw : G.D - 1 + a0 < a1 + 2 - G.D) (Wc : ℕ → G.Block → ℝ) (hWc0 : ∀ c b, 0 ≤ Wc c b)
    (hwit : ∀ (x : St4) (N : ℕ) (cur : G.Block),
      (witAutG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin x) εf).V N (.inl 0) cur ≤ Wc (cmin x) cur)
    (r0 : G.Block) {F0 : ℝ}
    (hfam : ∀ N : ℕ, (famAutG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s)
      (fun x mb => Wc (cmin x) mb)).V N (.B, false, r0) r0 ≤ F0)
    (F : Finset (G.CRoute × G.Wit))
    (hF : ∀ f ∈ F, f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) ∧
      f.2.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) f.1)
    (hinj : Set.InjOn famEnc (F : Set (G.CRoute × G.Wit))) :
    ∑ f ∈ F, ((f.1.blocks ++ f.2.blocks).tail.map εf).prod *
      Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤ F0 := by
  set mw : G.CRoute × G.Wit → List (G.Move ⊕ Unit) := fun f => markAt f.1.word (markPos f.1 f.2) with hmw
  set FA := famAutG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s) (fun x mb => Wc (cmin x) mb) with hFA
  -- the facts of one family unit
  have hunit : ∀ f ∈ F,
      FA.Gram (.B, false, r0) r0 (mw f) ∧
      FA.wt (.B, false, r0) r0 (mw f) = gwt (t2gG εf μ s) r0 f.1.word *
        Wc (cmin (st4Fin .B (splitMark (mw f)).1)) (markBlock r0 (splitMark (mw f)).1) ∧
      f.1.word = (splitMark (mw f)).1 ++ (splitMark (mw f)).2 ∧
      endBlock r0 f.1.word = f.1.last ∧
      (witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (splitMark (mw f)).1)) 0).Gram (.inl 0)
        (markBlock r0 (splitMark (mw f)).1) (witWord f.2) ∧
      (witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (splitMark (mw f)).1)) 0).e
        ((witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (splitMark (mw f)).1)) 0).fq
          (.inl 0) (witWord f.2)) = 1 := by
    intro f hf
    obtain ⟨cr, wt⟩ := f
    obtain ⟨hr0, hok, hwok⟩ : cr.r 0 = r0 ∧ cr.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) ∧
        wt.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) cr := hF (cr, wt) hf
    obtain ⟨hg, hfin, hend⟩ := word_run hok
    rw [hr0] at hg hend
    have hsp : splitMark (mw (cr, wt)) = (cr.word.take (markPos cr wt), cr.word.drop (markPos cr wt)) :=
      splitMark_markAt _ _
    obtain ⟨hgram, hwt⟩ := famAutG_markAt G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2gG εf μ s)
      (fun x mb => Wc (cmin x) mb) r0 cr.word (markPos cr wt) hg hfin
    rw [hsp]
    refine ⟨hgram, ?_, (List.take_append_drop _ _).symm, hend, ?_⟩
    · rw [hwt, mbFin_eq_markBlock]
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
    show (witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 0).Gram
        (.inl 0) (markBlock r0 (cr.word.take (markPos cr wt))) (witWord wt) ∧
      (witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 0).e
        ((witAut (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin (st4Fin .B (cr.word.take (markPos cr wt)))) 0).fq
          (.inl 0) (witWord wt)) = 1
    rw [hst, hxb]
    refine wit_run hSw hwok _ 0 (fun j xb w he => ?_)
    subst he
    obtain ⟨-, -, hch, hspan⟩ := hwok
    exact walk_cmin hSw hch hspan hstB hstAC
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
      FA.wt (.B, false, r0) r0 m := by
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
    set M := witAutG (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (cmin x0) εf with hM
    have hwt : ∀ f ∈ F.filter (fun f => mw f = mw f0),
        ((witWord f.2).map fun t => εf (witBlk t)).prod = M.wt (.inl 0) b0 (witWord f.2) := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      have he := (hunit f hfm.1).2.2.2.2.2
      rw [hfm.2] at he
      rw [hM, witAutG_wt, witAutG_fq _ _ _ _ _ 0, witAutG_e _ _ _ _ _ 0, he, mul_one]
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
    have hwfib : ∑ f ∈ F with mw f = mw f0, ((witWord f.2).map fun t => εf (witBlk t)).prod ≤ Wc (cmin x0) b0 := by
      rw [Finset.sum_congr rfl hwt, ← Finset.sum_image hinjw]
      refine (WAut.sum_wt_le M (fun _ _ _ => hε _) (fun q => (witAutG_e _ _ _ _ _ 0 q).symm ▸
          witAut_e_nonneg _ _ _ _ _ q)
        (((F.filter (fun f => mw f = mw f0)).image (fun f : G.CRoute × G.Wit => witWord f.2)).sup List.length)
        (.inl 0) b0 _ ?_).trans (hwit x0 _ b0)
      intro u hu
      obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.1 hu
      rw [Finset.mem_filter] at hfm
      have hgw := (hunit f hfm.1).2.2.2.2.1
      rw [hfm.2] at hgw
      exact ⟨(witAutG_gram _ _ _ _ _ 0 _ _ _).2 hgw, Finset.le_sup (f := List.length) hu⟩
    rw [hwt0]
    calc ∑ f ∈ F with mw f = mw f0, gwt (t2gG εf μ s) r0 f.1.word * ((witWord f.2).map fun t => εf (witBlk t)).prod
        = gwt (t2gG εf μ s) r0 f0.1.word *
            ∑ f ∈ F with mw f = mw f0, ((witWord f.2).map fun t => εf (witBlk t)).prod := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hfm => ?_
          rw [hword f hfm]
      _ ≤ gwt (t2gG εf μ s) r0 f0.1.word * Wc (cmin x0) b0 :=
          mul_le_mul_of_nonneg_left hwfib (gwt_nonneg (t2gG_nonneg hε _ _) _ _)
  refine (Finset.sum_le_sum hfib).trans ?_
  -- the family automaton
  refine (WAut.sum_wt_le FA (fun q cur t => ?_) (famAutG_e_nonneg _ _ _ _ _) ((F.image mw).sup List.length)
    (.B, false, r0) r0 (F.image mw) ?_).trans (hfam _)
  · obtain ⟨x, p, mb⟩ := q
    rcases t with m | u
    · exact t2gG_nonneg hε _ _ _ _
    · exact hWc0 _ _
  · intro m hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨(hunit f hf).1, Finset.le_sup (f := List.length) hm⟩

end S3Geom

end QECML
