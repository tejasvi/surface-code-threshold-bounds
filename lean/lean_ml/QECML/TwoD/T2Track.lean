import QECML.TwoD.T2Enc

/-!
# Tracked witness automaton: the span of the witness walk read exactly

The witness automaton `witAut` of `T2Enc` counts every on-route walk of at least `c_min` steps, whatever its span.
`witAutT` reads the span: its walk states carry the root `r` of the witness cluster and the flag
`Sw ≤ |cur - r|∞` of the current block, and a walk may end only where the flag holds. Its Bellman values depend on the
displacement `cur - r` of the current block (`WAut.V_le_blk`), through a walk value `Wwalk : ℤ × ℤ → ℝ` given by a
table.

* `WAut.V_le_blk`: the Bellman bound with values that depend on the state and the current block.
* `disp`, `linf`, `blockDist_eq_linf`, `sum_offsets_shift`: displacements from a root, and one-move sums of functions
  of the displacement.
* `witAutT`, `witAutT_walk`, `wit_runT`: the tracked witness automaton; the witness word of a valid witness of a cluster
  route is accepted from the walk state `(r, Sw ≤ |xb - r|∞)` at the branch block `xb`, with `r` the root of the
  witness cluster.
* `witAutT_le`: from a walk value that satisfies the one-move inequality at every displacement and excursion values
  that satisfy their Bellman inequalities, witness words weigh at most `[flag] + Wwalk (cur - r)` from a walk state.
-/

open Finset Classical

namespace QECML

namespace S3Geom

namespace WAut

variable {G : S3Geom} {Q T : Type} [Fintype T] (M : WAut G Q T)

/-- **Automaton bound with block-dependent values**: any `B : Q → G.Block → ℝ` with `B ≥ 0` and the Bellman
inequality `e q + Σ_t [allowed] g · B (next q) (next block) ≤ B q cur` at every state and block bounds `V N q cur`. -/
theorem V_le_blk (hg : ∀ q cur t, 0 ≤ M.g q cur t) (B : Q → G.Block → ℝ)
    (hB : ∀ q cur, M.e q + ∑ t : T, (if M.allowed q cur t then M.g q cur t * B (M.nq q t) (M.nb cur t) else 0) ≤
      B q cur)
    (hB0 : ∀ q cur, 0 ≤ B q cur) : ∀ (N : ℕ) (q : Q) (cur : G.Block), M.V N q cur ≤ B q cur := by
  intro N
  induction N with
  | zero =>
    intro q cur
    have h := hB q cur
    have hs : 0 ≤ ∑ t : T, (if M.allowed q cur t then M.g q cur t * B (M.nq q t) (M.nb cur t) else 0) :=
      Finset.sum_nonneg fun t _ => by
        split_ifs
        · exact mul_nonneg (hg q cur t) (hB0 _ _)
        · exact le_rfl
    show M.e q ≤ B q cur
    linarith
  | succ N ih =>
    intro q cur
    refine le_trans ?_ (hB q cur)
    show M.e q + ∑ t : T, _ ≤ _
    refine add_le_add le_rfl (Finset.sum_le_sum fun t _ => ?_)
    split_ifs
    · exact mul_le_mul_of_nonneg_left (ih _ _) (hg q cur t)
    · exact le_rfl

end WAut

variable {G : S3Geom}

/-! ### Displacements from a root -/

/-- The displacement of the block `b` from the block `r`. -/
def disp (r b : G.Block) : ℤ × ℤ := ((b.1.val : ℤ) - r.1.val, (b.2.val : ℤ) - r.2.val)

/-- The `ℓ∞` norm of a displacement. -/
def linf (u : ℤ × ℤ) : ℕ := max u.1.natAbs u.2.natAbs

theorem blockDist_eq_linf (r b : G.Block) : G.blockDist r b = linf (disp r b) := by
  simp only [blockDist, linf, disp, ndist_eq_natAbs]

theorem disp_self (r : G.Block) : disp r r = 0 := by
  simp [disp]

/-- **One-move sums of a function of the displacement from a root**: over the blocks `b` at offset
`D ≤ |b - cur|∞ ≤ A`, the sum of `F (b - r)` is at most the sum of `F (cur - r + v)` over `offBox D A`. -/
theorem sum_offsets_shift (D A : ℕ) (F : ℤ × ℤ → ℝ) (hF : ∀ v, 0 ≤ F v) (r cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), F (disp r b) ≤
      ∑ v ∈ offBox D A, F (disp r cur + v) := by
  have h := sum_offsets_le_gen (G := G) D A (fun v => F (disp r cur + v)) (fun v => hF _) cur
  refine le_of_eq_of_le (Finset.sum_congr rfl fun b _ => ?_) h
  congr 1
  simp only [disp, Prod.mk_add_mk]
  congr 1 <;> ring

/-! ### The tracked witness automaton -/

/-- **Tracked witness words**: a walk of `S0` steps in the walk states `inl (r, f)` (`r` the root of the witness
cluster, `f` whether the current block is at span `≥ Sw` from `r`), then possibly a link in `S1` to an excursion and
the excursion's moves (states `inr x`). Every token weighs `ε`; a word ends in a walk state whose flag holds, or in
the excursion state `A2`. -/
noncomputable def witAutT (D A0 A1 Sw : ℕ) (ε : ℝ) : WAut G ((G.Block × Bool) ⊕ St4) (G.Block ⊕ G.Move) where
  allowed := fun q cur t => match q, t with
    | .inl _, .inl b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0
    | .inl _, .inr (.link b) => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1
    | .inr x, .inr m => St4.allowed D A0 A1 x cur m
    | _, _ => False
  nq := fun q t => match q, t with
    | .inl (r, _), .inl b => .inl (r, decide (Sw ≤ G.blockDist r b))
    | .inl _, .inr _ => .inr .B
    | .inr x, .inr m => .inr (St4.next x m)
    | .inr x, .inl _ => .inr x
  nb := fun cur t => match t with
    | .inl b => b
    | .inr m => nextBlk cur m
  g := fun _ _ _ => ε
  e := fun q => match q with
    | .inl (_, f) => if f then 1 else 0
    | .inr x => if x = .A2 then 1 else 0

/-- The flag after a walk: unchanged after no step, else the span of the last block. -/
def walkFlag (Sw : ℕ) (r : G.Block) (f : Bool) (cur : G.Block) (w : List G.Block) : Bool :=
  if w = [] then f else decide (Sw ≤ G.blockDist r (lastOf cur w))

theorem witAutT_walk (D A0 A1 Sw : ℕ) (ε : ℝ) : ∀ (r : G.Block) (f : Bool) (cur : G.Block) (w : List G.Block)
    (rest : List (G.Block ⊕ G.Move)), S0Chain D A0 (cur :: w) →
    ((witAutT (G := G) D A0 A1 Sw ε).Gram (.inl (r, f)) cur (w.map Sum.inl ++ rest) ↔
      (witAutT (G := G) D A0 A1 Sw ε).Gram (.inl (r, walkFlag Sw r f cur w)) (lastOf cur w) rest) ∧
    (witAutT (G := G) D A0 A1 Sw ε).fq (.inl (r, f)) (w.map Sum.inl ++ rest) =
      (witAutT (G := G) D A0 A1 Sw ε).fq (.inl (r, walkFlag Sw r f cur w)) rest
  | r, f, cur, [], rest, _ => by
    simp only [List.map_nil, List.nil_append, walkFlag, ↓reduceIte]
    constructor <;> simp [lastOf]
  | r, f, cur, b :: w, rest, hch => by
    simp only [S0Chain, List.isChain_cons_cons] at hch
    have ih := witAutT_walk D A0 A1 Sw ε r (decide (Sw ≤ G.blockDist r b)) b w rest hch.2
    have hflag : walkFlag Sw r (decide (Sw ≤ G.blockDist r b)) b w = walkFlag Sw r f cur (b :: w) := by
      unfold walkFlag
      rcases w with _ | ⟨c, w⟩
      · simp [lastOf]
      · simp only [reduceCtorEq, ↓reduceIte]
        rw [Stage1.lastOf_cons cur b (c :: w)]
    have hlast : lastOf cur (b :: w) = lastOf b w := Stage1.lastOf_cons cur b w
    rw [hflag] at ih
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.cons_append, WAut.Gram, hlast]
      exact ⟨fun h => ih.1.1 h.2, fun h => ⟨hch.1, ih.1.2 h⟩⟩
    · rw [List.map_cons, List.cons_append, WAut.fq]
      exact ih.2

theorem witAutT_exc (D A0 A1 Sw : ℕ) (ε : ℝ) : ∀ (x : St4) (cur : G.Block) (ms : List G.Move),
    ((witAutT (G := G) D A0 A1 Sw ε).Gram (.inr x) cur (ms.map Sum.inr) ↔ st4Gram D A0 A1 x cur ms) ∧
    (witAutT (G := G) D A0 A1 Sw ε).fq (.inr x) (ms.map Sum.inr) = .inr (st4Fin x ms)
  | x, cur, [] => ⟨by simp [st4Gram, WAut.Gram], rfl⟩
  | x, cur, m :: ms => by
    have ih := witAutT_exc D A0 A1 Sw ε (St4.next x m) (nextBlk cur m) ms
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, WAut.Gram, st4Gram]
      exact and_congr Iff.rfl ih.1
    · rw [List.map_cons, WAut.fq]
      exact ih.2

/-- **The witness word of a valid witness** is a word of the tracked witness automaton from the walk state
`(r, Sw ≤ |xb - r|∞)` at the branch block `xb`, with `r` the root of the witness cluster, accepted at its end. -/
theorem wit_runT {D A0 A1 Sw : ℕ} (hSw : A0 < Sw) {cr : G.CRoute} {wt : G.Wit} (hwok : wt.OK D A0 A1 Sw cr)
    (ε : ℝ) :
    (witAutT (G := G) D A0 A1 Sw ε).Gram (.inl (cr.r wt.jx, decide (Sw ≤ G.blockDist (cr.r wt.jx) wt.xb))) wt.xb
        (witWord wt) ∧
      (witAutT (G := G) D A0 A1 Sw ε).e ((witAutT (G := G) D A0 A1 Sw ε).fq
        (.inl (cr.r wt.jx, decide (Sw ≤ G.blockDist (cr.r wt.jx) wt.xb))) (witWord wt)) = 1 := by
  cases wt with
  | on j xb w =>
    obtain ⟨-, -, hch, hspan⟩ := hwok
    have h := witAutT_walk D A0 A1 Sw ε (cr.r j) (decide (Sw ≤ G.blockDist (cr.r j) xb)) xb w [] hch
    rw [List.append_nil] at h
    refine ⟨h.1.2 trivial, ?_⟩
    show (witAutT (G := G) D A0 A1 Sw ε).e ((witAutT (G := G) D A0 A1 Sw ε).fq
      (.inl (cr.r j, decide (Sw ≤ G.blockDist (cr.r j) xb))) (witWord (.on j xb w))) = 1
    rw [show witWord (.on j xb w) = w.map Sum.inl from rfl, h.2]
    have hf : walkFlag Sw (cr.r j) (decide (Sw ≤ G.blockDist (cr.r j) xb)) xb w = true := by
      unfold walkFlag
      split_ifs with hw
      · subst hw
        have h0 : lastOf xb [] = xb := by simp [lastOf]
        rw [h0] at hspan
        exact decide_eq_true hspan
      · exact decide_eq_true hspan
    show (if walkFlag Sw (cr.r j) (decide (Sw ≤ G.blockDist (cr.r j) xb)) xb w then (1 : ℝ) else 0) = 1
    rw [hf]
    rfl
  | off jx xb w ex =>
    obtain ⟨-, -, hch, hexok, hlo, hhi, hspan⟩ := hwok
    have h := witAutT_walk D A0 A1 Sw ε (cr.r jx) (decide (Sw ≤ G.blockDist (cr.r jx) xb)) xb w
      (Sum.inr (Move.link (ex.r 0)) :: ex.word.map Sum.inr) hch
    have hx := witAutT_exc (G := G) D A0 A1 Sw ε .B (ex.r 0) ex.word
    refine ⟨h.1.2 ⟨⟨hlo, hhi⟩, hx.1.2 (word_run hexok).1⟩, ?_⟩
    show (witAutT (G := G) D A0 A1 Sw ε).e ((witAutT (G := G) D A0 A1 Sw ε).fq
      (.inl (cr.r jx, decide (Sw ≤ G.blockDist (cr.r jx) xb))) (witWord (.off jx xb w ex))) = 1
    rw [show witWord (.off jx xb w ex) = w.map Sum.inl ++ Sum.inr (Move.link (ex.r 0)) :: ex.word.map Sum.inr
      from rfl, h.2]
    show (witAutT (G := G) D A0 A1 Sw ε).e ((witAutT (G := G) D A0 A1 Sw ε).fq (.inr .B) (ex.word.map Sum.inr)) = 1
    rw [hx.2, word_fin_A2 hSw hexok hspan]
    rfl

/-- Bellman values of the tracked witness automaton: `[f] + Wwalk (cur - r)` in the walk state `(r, f)`, the
excursion values in the excursion states. -/
noncomputable def witValT (exV : St4 → ℝ) (Ww : ℤ × ℤ → ℝ) : (G.Block × Bool) ⊕ St4 → G.Block → ℝ
  | .inl (r, f), cur => (if f then 1 else 0) + Ww (disp r cur)
  | .inr x, _ => exV x

/-- **The tracked witness factor**: if the walk value `Ww` satisfies the one-move inequality at every displacement
`u` (steps to `u + v`, `v ∈ offBox D A0`, each ending there when `Sw ≤ |u + v|∞`, plus a link in `S1` to an
excursion) and the excursion values satisfy their Bellman inequalities, then tracked witness words from any state and
block weigh at most `witValT`. -/
theorem witAutT_le {D A0 A1 Sw : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (n1 : ℝ)
    (hc1 : ∀ cur : G.Block,
      ((univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1)).card : ℝ) ≤ n1)
    (exV : St4 → ℝ) (hexV0 : ∀ x, 0 ≤ exV x)
    (hexV : ∀ (x : St4) (cur : G.Block), (if x = .A2 then (1 : ℝ) else 0) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then ε * exV (St4.next x m) else 0) ≤ exV x)
    (Ww : ℤ × ℤ → ℝ) (hWw0 : ∀ u, 0 ≤ Ww u)
    (hWw : ∀ u : ℤ × ℤ, ∑ v ∈ offBox D A0, ε * ((if Sw ≤ linf (u + v) then (1 : ℝ) else 0) + Ww (u + v)) +
      ε * n1 * exV .B ≤ Ww u) :
    ∀ (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block),
      (witAutT (G := G) D A0 A1 Sw ε).V N q cur ≤ witValT exV Ww q cur := by
  have hval0 : ∀ q cur, 0 ≤ witValT (G := G) exV Ww q cur := by
    intro q cur
    rcases q with ⟨r, f⟩ | x
    · exact add_nonneg (by split_ifs <;> norm_num) (hWw0 _)
    · exact hexV0 x
  refine WAut.V_le_blk _ (fun _ _ _ => hε) (witValT exV Ww) (fun q cur => ?_) hval0
  rw [Fintype.sum_sum_type]
  rcases q with ⟨r, f⟩ | x
  · -- the walk: steps in `S0` (flag of the next block), or the link to an excursion
    have hsteps : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inl b) then
        (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inl b) *
          witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inl b))
            ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inl b)) else 0) ≤
        ∑ v ∈ offBox D A0, ε * ((if Sw ≤ linf (disp r cur + v) then (1 : ℝ) else 0) + Ww (disp r cur + v)) := by
      have hF : ∀ u : ℤ × ℤ, 0 ≤ ε * ((if Sw ≤ linf u then (1 : ℝ) else 0) + Ww u) :=
        fun u => mul_nonneg hε (add_nonneg (by split_ifs <;> norm_num) (hWw0 u))
      refine le_trans (le_of_eq ?_) (sum_offsets_shift D A0
        (fun u => ε * ((if Sw ≤ linf u then (1 : ℝ) else 0) + Ww u)) hF r cur)
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0
      · rw [ite_eq_left (show (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inl b) from h), ite_eq_left h]
        show ε * ((if decide (Sw ≤ G.blockDist r b) = true then (1 : ℝ) else 0) + Ww (disp r b)) = _
        rw [blockDist_eq_linf r b]
        simp only [decide_eq_true_eq]
      · rw [ite_eq_right (show ¬ (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inl b) from h), ite_eq_right h]
    have hmoves : ∑ m : G.Move, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr m) then
        (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inr m) *
          witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inr m))
            ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inr m)) else 0) ≤ ε * n1 * exV .B := by
      rw [sum_move]
      have h1 : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.step b)) then
          (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inr (.step b)) *
            witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inr (.step b)))
              ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inr (.step b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h3 : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.leaf b)) then
          (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inr (.leaf b)) *
            witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inr (.leaf b)))
              ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inr (.leaf b))) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
      have h2 : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.link b)) then
          (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inr (.link b)) *
            witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inr (.link b)))
              ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inr (.link b))) else 0) ≤ ε * n1 * exV .B := by
        have hcnt : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.link b))
            then (witAutT (G := G) D A0 A1 Sw ε).g (.inl (r, f)) cur (.inr (.link b)) *
              witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inl (r, f)) (.inr (.link b)))
                ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inr (.link b))) else 0) =
            ε * exV .B * ((univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1)).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h : D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1
          · rw [ite_eq_left (show (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.link b)) from h),
              ite_eq_left h]
            show ε * exV .B = ε * exV .B * ((1 : ℕ) : ℝ)
            simp
          · rw [ite_eq_right (show ¬ (witAutT (G := G) D A0 A1 Sw ε).allowed (.inl (r, f)) cur (.inr (.link b)) from h),
              ite_eq_right h]
        rw [hcnt, mul_assoc ε n1, mul_comm n1 (exV .B), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hc1 cur) (mul_nonneg hε (hexV0 _))
      rw [h1, h3]
      linarith
    have he : (witAutT (G := G) D A0 A1 Sw ε).e (.inl (r, f)) = if f then 1 else 0 := rfl
    rw [he]
    have hW := hWw (disp r cur)
    show _ ≤ (if f then (1 : ℝ) else 0) + Ww (disp r cur)
    linarith
  · -- the excursion: the Bellman inequality of the excursion values
    have hwalk : ∑ b : G.Block, (if (witAutT (G := G) D A0 A1 Sw ε).allowed (.inr x) cur (.inl b) then
        (witAutT (G := G) D A0 A1 Sw ε).g (.inr x) cur (.inl b) *
          witValT exV Ww ((witAutT (G := G) D A0 A1 Sw ε).nq (.inr x) (.inl b))
            ((witAutT (G := G) D A0 A1 Sw ε).nb cur (.inl b)) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => h)
    rw [hwalk, zero_add]
    exact hexV x cur

/-! ### The tracked family automaton -/

/-- The root of the current cluster after a move: a link moves it to its target. -/
def rootNext (r : G.Block) : G.Move → G.Block
  | .link b => b
  | _ => r

/-- The root after a word. -/
def rootFin : G.Block → List G.Move → G.Block
  | r, [] => r
  | r, m :: ms => rootFin (rootNext r m) ms

/-- The block of the last move of a word (`mb` if there is none). -/
def mbFin : G.Block → List G.Move → G.Block
  | mb, [] => mb
  | _, m :: ms => mbFin m.blk ms

/-- **Tracked family words**: the family words of `famAut`, with the root `r` of the current cluster and the block
`mb` of the last move in the state (`mb` is the branch block of a witness marked now: the current block, or the leaf
just read). Moves weigh `tg`; the mark weighs `Wm (mb - r)`. -/
noncomputable def famAutT (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Wm : ℤ × ℤ → ℝ) :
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
    | (_, _, r, mb), .inr _ => Wm (disp r mb)
  e := fun q => match q with
    | (.B, true, _, _) => 0
    | (_, true, _, _) => 1
    | (_, false, _, _) => 0

theorem famAutT_gram_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Wm : ℤ × ℤ → ℝ) :
    ∀ (x : St4) (p : Bool) (r mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutT (G := G) D A0 A1 tg Wm).Gram (x, p, r, mb) cur (ms.map Sum.inl ++ rest) ↔
      st4Gram D A0 A1 x cur ms ∧
        (famAutT (G := G) D A0 A1 tg Wm).Gram (st4Fin x ms, p, rootFin r ms, mbFin mb ms) (endBlock cur ms) rest
  | x, p, r, mb, cur, [], rest => by simp [st4Gram, st4Fin, rootFin, mbFin, endBlock]
  | x, p, r, mb, cur, m :: ms, rest => by
    rw [List.map_cons, List.cons_append, WAut.Gram, st4Gram, endBlock_cons]
    have ih := famAutT_gram_inl D A0 A1 tg Wm (St4.next x m) p (rootNext r m) m.blk (nextBlk cur m) ms rest
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (ih.1 h2).1⟩, (ih.1 h2).2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, ih.2 ⟨h2, h3⟩⟩⟩

theorem famAutT_wt_inl (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Wm : ℤ × ℤ → ℝ) :
    ∀ (x : St4) (p : Bool) (r mb cur : G.Block) (ms : List G.Move) (rest : List (G.Move ⊕ Unit)),
    (famAutT (G := G) D A0 A1 tg Wm).wt (x, p, r, mb) cur (ms.map Sum.inl ++ rest) =
      gwt tg cur ms *
        (famAutT (G := G) D A0 A1 tg Wm).wt (st4Fin x ms, p, rootFin r ms, mbFin mb ms) (endBlock cur ms) rest
  | x, p, r, mb, cur, [], rest => by simp [gwt, st4Fin, rootFin, mbFin, endBlock]
  | x, p, r, mb, cur, m :: ms, rest => by
    have ih := famAutT_wt_inl D A0 A1 tg Wm (St4.next x m) p (rootNext r m) m.blk (nextBlk cur m) ms rest
    rw [List.map_cons, List.cons_append, endBlock_cons]
    show tg cur m * (famAutT (G := G) D A0 A1 tg Wm).wt (St4.next x m, p, rootNext r m, m.blk) (nextBlk cur m)
        (ms.map Sum.inl ++ rest) =
      tg cur m * gwt tg (nextBlk cur m) ms *
        (famAutT (G := G) D A0 A1 tg Wm).wt (st4Fin (St4.next x m) ms, p, rootFin (rootNext r m) ms,
          mbFin m.blk ms) (endBlock (nextBlk cur m) ms) rest
    rw [ih]
    ring

/-- **A marked route word** from a root `cur` (state `(B, false, cur, cur)`) is a tracked family word; its weight is
the route word's weight times the mark weight `Wm (mb - r)` at the root `r` and the block `mb` read before the mark. -/
theorem famAutT_markAt (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Wm : ℤ × ℤ → ℝ) (cur : G.Block)
    (ms : List G.Move) (p : ℕ) (hg : st4Gram D A0 A1 .B cur ms) (hfin : st4Fin .B ms ≠ .B) :
    (famAutT (G := G) D A0 A1 tg Wm).Gram (.B, false, cur, cur) cur (markAt ms p) ∧
      (famAutT (G := G) D A0 A1 tg Wm).wt (.B, false, cur, cur) cur (markAt ms p) =
        gwt tg cur ms * Wm (disp (rootFin cur (ms.take p)) (mbFin cur (ms.take p))) := by
  have hsplit : ms = ms.take p ++ ms.drop p := (List.take_append_drop p ms).symm
  rw [hsplit] at hg hfin
  rw [st4Gram_append] at hg
  rw [st4Fin_append] at hfin
  set x := st4Fin .B (ms.take p) with hx
  set r := rootFin cur (ms.take p) with hr
  set mb := mbFin cur (ms.take p) with hmb
  have hend : (famAutT (G := G) D A0 A1 tg Wm).wt (st4Fin x (ms.drop p), true, rootFin r (ms.drop p),
      mbFin mb (ms.drop p)) (endBlock (endBlock cur (ms.take p)) (ms.drop p)) [] = 1 := by
    show (famAutT (G := G) D A0 A1 tg Wm).e (st4Fin x (ms.drop p), true, rootFin r (ms.drop p),
      mbFin mb (ms.drop p)) = 1
    revert hfin
    cases st4Fin x (ms.drop p) <;> intro hfin <;> first | exact absurd rfl hfin | rfl
  refine ⟨?_, ?_⟩
  · unfold markAt
    rw [famAutT_gram_inl]
    refine ⟨hg.1, ?_⟩
    refine ⟨trivial, ?_⟩
    have := (famAutT_gram_inl D A0 A1 tg Wm x true r mb (endBlock cur (ms.take p)) (ms.drop p) []).2
      ⟨hg.2, trivial⟩
    rw [List.append_nil] at this
    exact this
  · unfold markAt
    rw [famAutT_wt_inl]
    show gwt tg cur (ms.take p) * (Wm (disp r mb) * (famAutT (G := G) D A0 A1 tg Wm).wt (x, true, r, mb)
      (endBlock cur (ms.take p)) ((ms.drop p).map Sum.inl)) = _
    have h2 := famAutT_wt_inl D A0 A1 tg Wm x true r mb (endBlock cur (ms.take p)) (ms.drop p) []
    rw [List.append_nil] at h2
    rw [h2, hend]
    conv_rhs => rw [hsplit, gwt_append]
    ring

/-! ### The root and the branch block at the mark -/

theorem rootFin_append : ∀ (r : G.Block) (u v : List G.Move), rootFin r (u ++ v) = rootFin (rootFin r u) v
  | _, [], _ => rfl
  | r, m :: u, v => rootFin_append (rootNext r m) u v

theorem rootFin_noLink : ∀ (r : G.Block) (l : List G.Move), (∀ m ∈ l, ∀ b, m ≠ .link b) → rootFin r l = r
  | _, [], _ => rfl
  | r, m :: l, h => by
    have hm : rootNext r m = r := by
      cases m with
      | step b => rfl
      | link b => exact absurd rfl (h (.link b) (List.mem_cons_self) b)
      | leaf b => rfl
    show rootFin (rootNext r m) l = r
    rw [hm]
    exact rootFin_noLink r l fun m' hm' => h m' (List.mem_cons_of_mem _ hm')

theorem segW_noLink (cr : G.CRoute) (i : ℕ) : ∀ m ∈ cr.segW i, ∀ b, m ≠ .link b := by
  intro m hm b hmb
  subst hmb
  simp [CRoute.segW] at hm

theorem rootFin_preW (cr : G.CRoute) : ∀ j : ℕ, rootFin (cr.r 0) (cr.preW j) = cr.r j
  | 0 => rfl
  | j + 1 => by
    rw [preW_succ, rootFin_append, rootFin_preW cr j, rootFin_append,
      rootFin_noLink _ _ (segW_noLink cr j)]
    rfl

/-- The root after the moves before the witness mark is the root of the witness cluster. -/
theorem rootFin_markPos {cr : G.CRoute} {wt : G.Wit} (hj : wt.jx ≤ cr.n)
    (hk : markOff cr wt.jx wt.xb ≤ (cr.segW wt.jx).length) :
    rootFin (cr.r 0) (cr.word.take (markPos cr wt)) = cr.r wt.jx := by
  rw [markPos, take_markPos hj hk, rootFin_append, rootFin_preW,
    rootFin_noLink _ _ (fun m hm => segW_noLink cr wt.jx m (List.mem_of_mem_take hm))]

theorem mbFin_nonempty : ∀ (l : List G.Move), l ≠ [] → ∀ x y : G.Block, mbFin x l = mbFin y l
  | [], h, _, _ => absurd rfl h
  | _ :: _, _, _, _ => rfl

/-- The block read last before the mark is the branch block `markBlock`. -/
theorem mbFin_eq_markBlock : ∀ (pre : List G.Move) (r0 : G.Block), mbFin r0 pre = markBlock r0 pre
  | [], _ => rfl
  | [m], r0 => by
    cases m with
    | step b => rfl
    | link b => rfl
    | leaf b => rfl
  | m :: m' :: pre, r0 => by
    have ih := mbFin_eq_markBlock (m' :: pre) (nextBlk r0 m)
    have h1 : mbFin r0 (m :: m' :: pre) = mbFin (nextBlk r0 m) (m' :: pre) := rfl
    have h2 : markBlock r0 (m :: m' :: pre) = markBlock (nextBlk r0 m) (m' :: pre) := by
      unfold markBlock
      rw [List.getLast?_cons_cons, endBlock_cons]
    rw [h1, h2, ih]

end S3Geom

end QECML
