import QECML.TwoD.T2Track

/-!
# The tracked family factor

Bellman values of the tracked family automaton `famAutT` of `T2Track` (states `(x, p, r, mb)`: grammar state, mark
placed, root of the current cluster, block of the last move). After the mark the values are those of `famAut`
(`post x`). Before the mark they depend on the displacement of the current block from the root: `αA (cur - r)` in the
step states `A1`, `A2`, the constant `αB` at a root, and `Wm (mb - r) · post C + u1 · αB` after a leaf. In
configurations that no word reaches (a root state away from its root, a step state whose last block is not the current
block) the crude constants `Bcr`, `Acr` are used.

* `sum_step_tracked`: one-move step sums of a function of the displacement, against the offset weights `T`.
* `famValT`, `famAutT_le`: the Bellman values and the factor bound, from the one-move inequality of `αA` at every
  displacement, the inequality of `αB`, the crude inequalities and the after-mark inequalities.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- **Tracked step sums**: if the step weights from `cur` to the blocks at offsets `D ≤ |b - cur|∞ ≤ A` are bounded by
`T (b - cur)`, the steps' weighted sum of
`F (b - r)` is at most `Σ_{v ∈ offBox D A} T v · F (cur - r + v)`. -/
theorem sum_step_tracked {D A : ℕ} {tg : G.Block → G.Move → ℝ} {T : ℤ × ℤ → ℝ}
    (hT : ∀ cur b, D ≤ G.blockDist cur b → G.blockDist cur b ≤ A → tg cur (.step b) ≤ T (disp cur b))
    (F : ℤ × ℤ → ℝ) (hF : ∀ u, 0 ≤ F u)
    (hT0 : ∀ v, 0 ≤ T v) (r cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), tg cur (.step b) * F (disp r b) ≤
      ∑ v ∈ offBox D A, T v * F (disp r cur + v) := by
  have h := sum_offsets_le_gen (G := G) D A (fun v => T v * F (disp r cur + v))
    (fun v => mul_nonneg (hT0 v) (hF _)) cur
  refine le_trans (Finset.sum_le_sum fun b hb => ?_) h
  have hd : disp r b = disp r cur + ((b.1.val : ℤ) - cur.1.val, (b.2.val : ℤ) - cur.2.val) := by
    simp only [disp, Prod.mk_add_mk]
    congr 1 <;> ring
  rw [hd]
  rw [Finset.mem_filter] at hb
  exact mul_le_mul_of_nonneg_right (hT cur b hb.2.1 hb.2.2) (hF _)

/-- Bellman values of the tracked family automaton. -/
noncomputable def famValT (Wm αA : ℤ × ℤ → ℝ) (αB Acr Bcr u1 : ℝ) (post : St4 → ℝ) :
    St4 × Bool × G.Block × G.Block → G.Block → ℝ
  | (x, true, _, _), _ => post x
  | (.B, false, r, mb), cur => if cur = r ∧ mb = r then αB else Bcr
  | (.A1, false, r, mb), cur => if mb = cur then αA (disp r cur) else Acr
  | (.A2, false, r, mb), cur => if mb = cur then αA (disp r cur) else Acr
  | (.C, false, r, mb), _ => Wm (disp r mb) * post .C + u1 * αB

theorem famValT_post (Wm αA : ℤ × ℤ → ℝ) (αB Acr Bcr u1 : ℝ) (post : St4 → ℝ) (x : St4) (r mb cur : G.Block) :
    famValT (G := G) Wm αA αB Acr Bcr u1 post (x, true, r, mb) cur = post x := by
  cases x <;> rfl

theorem famValT_step (Wm αA : ℤ × ℤ → ℝ) (αB Acr Bcr u1 : ℝ) (post : St4 → ℝ) (x : St4) (hx : x ≠ .B)
    (hx' : x ≠ .C) (r b : G.Block) :
    famValT (G := G) Wm αA αB Acr Bcr u1 post (x, false, r, b) b = αA (disp r b) := by
  cases x
  · exact absurd rfl hx
  · simp [famValT]
  · simp [famValT]
  · exact absurd rfl hx'

theorem famValT_root (Wm αA : ℤ × ℤ → ℝ) (αB Acr Bcr u1 : ℝ) (post : St4 → ℝ) (b : G.Block) :
    famValT (G := G) Wm αA αB Acr Bcr u1 post (.B, false, b, b) b = αB := by
  simp [famValT]

/-- **The tracked family factor**: with step weights bounded by the offset weights `T`, one-move sums `u0, u1, l0`,
leaves of weight `εl`, mark weights `0 ≤ Wm ≤ Wmax`, after-mark values `post` and before-mark values `αA` (with the
one-move inequality at every displacement), `αB`, `Acr`, `Bcr`, tracked family words from any state and block weigh
at most `famValT`. -/
theorem famAutT_le {D A0 A1 : ℕ} {tg : G.Block → G.Move → ℝ} {Wm : ℤ × ℤ → ℝ}
    (htg : ∀ cur m, 0 ≤ tg cur m) {T : ℤ × ℤ → ℝ} (hT0 : ∀ v, 0 ≤ T v)
    (hT : ∀ cur b, D ≤ G.blockDist cur b → G.blockDist cur b ≤ A0 → tg cur (.step b) ≤ T (disp cur b))
    {u0 u1 l0 εl : ℝ}
    (hu0 : ∀ cur : G.Block,
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), tg cur (.step b) ≤ u0)
    (hu1 : ∀ cur : G.Block,
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1), tg cur (.link b) ≤ u1)
    (hu1_0 : 0 ≤ u1) (hleaf : ∀ cur b, tg cur (.leaf b) = εl) (hεl : 0 ≤ εl)
    (hl0 : ∀ cur : G.Block,
      ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), tg cur (.leaf b) ≤ l0)
    {post : St4 → ℝ} (hpost0 : ∀ x, 0 ≤ post x) (hpA : post .A2 = post .A1)
    (hpost : ∀ (x : St4) (cur : G.Block), (match x with | .B => (0 : ℝ) | _ => 1) +
      ∑ m : G.Move, (if St4.allowed D A0 A1 x cur m then tg cur m * post (St4.next x m) else 0) ≤ post x)
    {Wmax : ℝ} (hWm0 : ∀ u, 0 ≤ Wm u) (hWmax : ∀ u, Wm u ≤ Wmax)
    {αA : ℤ × ℤ → ℝ} {αB Acr Bcr : ℝ} (hαA0 : ∀ u, 0 ≤ αA u) (hαAcr : ∀ u, αA u ≤ Acr) (hαB0 : 0 ≤ αB)
    (hA : ∀ u : ℤ × ℤ, Wm u * post .A1 + ∑ v ∈ offBox D A0, T v * αA (u + v) + u1 * αB ≤ αA u)
    (hB : Wm 0 * post .B + ∑ v ∈ offBox D A0, T v * αA v +
      ∑ v ∈ offBox D A0, εl * (Wm v * post .C + u1 * αB) ≤ αB)
    (hAcr : Wmax * post .A1 + u0 * Acr + u1 * αB ≤ Acr) (hBcr1 : αB ≤ Bcr)
    (hBcr : Wmax * post .B + u0 * Acr + l0 * (Wmax * post .C + u1 * αB) ≤ Bcr) :
    ∀ (N : ℕ) (q : St4 × Bool × G.Block × G.Block) (cur : G.Block),
      (famAutT (G := G) D A0 A1 tg Wm).V N q cur ≤ famValT Wm αA αB Acr Bcr u1 post q cur := by
  have hAcr0 : 0 ≤ Acr := (hαA0 0).trans (hαAcr 0)
  have hBcr0 : 0 ≤ Bcr := hαB0.trans hBcr1
  have hC0 : ∀ u, 0 ≤ Wm u * post .C + u1 * αB := fun u =>
    add_nonneg (mul_nonneg (hWm0 u) (hpost0 _)) (mul_nonneg hu1_0 hαB0)
  have hval0 : ∀ q cur, 0 ≤ famValT (G := G) Wm αA αB Acr Bcr u1 post q cur := by
    rintro ⟨x, p, r, mb⟩ cur
    cases p
    · cases x
      · show 0 ≤ (if cur = r ∧ mb = r then αB else Bcr)
        split_ifs
        · exact hαB0
        · exact hBcr0
      · show 0 ≤ (if mb = cur then αA (disp r cur) else Acr)
        split_ifs
        · exact hαA0 _
        · exact hAcr0
      · show 0 ≤ (if mb = cur then αA (disp r cur) else Acr)
        split_ifs
        · exact hαA0 _
        · exact hAcr0
      · exact hC0 _
    · rw [famValT_post]
      exact hpost0 x
  -- the move sums of the three kinds, as sums over the allowed blocks
  have hsum : ∀ (cur : G.Block) (q : St4 × Bool × G.Block × G.Block) (P : G.Block → Prop) [DecidablePred P]
      (k : G.Block → G.Move)
      (val : G.Block → ℝ), (∀ b, (famAutT (G := G) D A0 A1 tg Wm).allowed q cur (.inl (k b)) ↔ P b) →
      (∀ b, (famAutT (G := G) D A0 A1 tg Wm).g q cur (.inl (k b)) *
        famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq q (.inl (k b)))
          ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inl (k b))) = tg cur (k b) * val b) →
      ∑ b : G.Block, (if (famAutT (G := G) D A0 A1 tg Wm).allowed q cur (.inl (k b)) then
        (famAutT (G := G) D A0 A1 tg Wm).g q cur (.inl (k b)) *
          famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq q (.inl (k b)))
            ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inl (k b))) else 0) =
        ∑ b ∈ univ.filter P, tg cur (k b) * val b := by
    intro cur q P _ k val hP hv
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : P b
    · rw [ite_eq_left ((hP b).2 h), ite_eq_left h, hv b]
    · rw [ite_eq_right (fun h' => h ((hP b).1 h')), ite_eq_right h]
  have hzero : ∀ (cur : G.Block) (q : St4 × Bool × G.Block × G.Block) (k : G.Block → G.Move),
      (∀ b, ¬ (famAutT (G := G) D A0 A1 tg Wm).allowed q cur (.inl (k b))) →
      ∑ b : G.Block, (if (famAutT (G := G) D A0 A1 tg Wm).allowed q cur (.inl (k b)) then
        (famAutT (G := G) D A0 A1 tg Wm).g q cur (.inl (k b)) *
          famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq q (.inl (k b)))
            ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inl (k b))) else 0) = 0 :=
    fun cur q k hk => Finset.sum_eq_zero fun b _ => ite_eq_right (hk b)
  -- crude bounds of the step, link and leaf sums
  have hstepcr : ∀ (cur r : G.Block), ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
      tg cur (.step b) * αA (disp r b) ≤ u0 * Acr := by
    intro cur r
    calc ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), tg cur (.step b) * αA (disp r b)
        ≤ ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), tg cur (.step b) * Acr :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hαAcr _) (htg _ _)
      _ = (∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0), tg cur (.step b)) * Acr := by
          rw [Finset.sum_mul]
      _ ≤ u0 * Acr := mul_le_mul_of_nonneg_right (hu0 cur) hAcr0
  have hlink : ∀ cur : G.Block, ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1),
      tg cur (.link b) * αB ≤ u1 * αB := by
    intro cur
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hu1 cur) hαB0
  refine WAut.V_le_blk _ (fun q cur t => ?_) (famValT Wm αA αB Acr Bcr u1 post) (fun q cur => ?_) hval0
  · obtain ⟨x, p, r, mb⟩ := q
    rcases t with m | u
    · exact htg cur m
    · exact hWm0 _
  · obtain ⟨x, p, r, mb⟩ := q
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    cases p with
    | true =>
      have hinl : (∑ m : G.Move, if (famAutT (G := G) D A0 A1 tg Wm).allowed (x, true, r, mb) cur (.inl m) then
          (famAutT (G := G) D A0 A1 tg Wm).g (x, true, r, mb) cur (.inl m) *
            famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq (x, true, r, mb) (.inl m))
              ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inl m)) else 0) =
          ∑ m : G.Move, if St4.allowed D A0 A1 x cur m then tg cur m * post (St4.next x m) else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases h : St4.allowed D A0 A1 x cur m
        · rw [ite_eq_left (show (famAutT (G := G) D A0 A1 tg Wm).allowed (x, true, r, mb) cur (.inl m) from h),
            ite_eq_left h]
          show tg cur m * famValT Wm αA αB Acr Bcr u1 post (St4.next x m, true, rootNext r m, m.blk)
            (nextBlk cur m) = _
          rw [famValT_post]
        · rw [ite_eq_right (show ¬ (famAutT (G := G) D A0 A1 tg Wm).allowed (x, true, r, mb) cur (.inl m) from h),
            ite_eq_right h]
      have hinr : (if (famAutT (G := G) D A0 A1 tg Wm).allowed (x, true, r, mb) cur (.inr default) then
          (famAutT (G := G) D A0 A1 tg Wm).g (x, true, r, mb) cur (.inr default) *
            famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq (x, true, r, mb) (.inr default))
              ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inr default)) else 0) = 0 :=
        ite_eq_right (fun h => h)
      have he : (famAutT (G := G) D A0 A1 tg Wm).e (x, true, r, mb) = (match x with | .B => (0 : ℝ) | _ => 1) := by
        cases x <;> rfl
      rw [hinl, hinr, add_zero, famValT_post]
      cases x <;> first | exact hpost .B cur | exact hpost .A1 cur | exact hpost .A2 cur | exact hpost .C cur
    | false =>
      have hinr : (if (famAutT (G := G) D A0 A1 tg Wm).allowed (x, false, r, mb) cur (.inr default) then
          (famAutT (G := G) D A0 A1 tg Wm).g (x, false, r, mb) cur (.inr default) *
            famValT Wm αA αB Acr Bcr u1 post ((famAutT (G := G) D A0 A1 tg Wm).nq (x, false, r, mb) (.inr default))
              ((famAutT (G := G) D A0 A1 tg Wm).nb cur (.inr default)) else 0) = Wm (disp r mb) * post x := by
        rw [ite_eq_left (show (famAutT (G := G) D A0 A1 tg Wm).allowed (x, false, r, mb) cur (.inr default)
          from trivial)]
        show Wm (disp r mb) * famValT Wm αA αB Acr Bcr u1 post (x, true, r, mb) cur = _
        rw [famValT_post]
      have he : (famAutT (G := G) D A0 A1 tg Wm).e (x, false, r, mb) = 0 := by
        cases x <;> rfl
      rw [hinr, he, zero_add, sum_move]
      cases x with
      | B =>
        rw [hsum cur (.B, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) Move.step
            (fun b => αA (disp r b)) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.step b) * famValT Wm αA αB Acr Bcr u1 post (.A1, false, r, b) b = _
              rw [famValT_step _ _ _ _ _ _ _ .A1 (by decide) (by decide)]),
          hzero cur (.B, false, r, mb) Move.link (fun b h => h),
          hsum cur (.B, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) Move.leaf
            (fun b => Wm (disp r b) * post .C + u1 * αB) (fun b => Iff.rfl) (fun b => rfl), add_zero]
        have hleafsum : ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
            tg cur (.leaf b) * (Wm (disp r b) * post .C + u1 * αB) =
            ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
              εl * (Wm (disp r b) * post .C + u1 * αB) :=
          Finset.sum_congr rfl fun b _ => by rw [hleaf]
        rw [hleafsum]
        by_cases hc : cur = r ∧ mb = r
        · obtain ⟨h1, h2⟩ := hc
          have hs := sum_step_tracked (D := D) (A := A0) hT αA hαA0 hT0 r cur
          have hl := sum_offsets_shift D A0 (fun u => εl * (Wm u * post .C + u1 * αB))
            (fun u => mul_nonneg hεl (hC0 u)) r cur
          rw [h1] at hs hl
          rw [h1, h2, famValT_root]
          simp only [disp_self, zero_add] at hs hl ⊢
          linarith
        · show _ ≤ (if cur = r ∧ mb = r then αB else Bcr)
          rw [ite_eq_right hc]
          have hs := hstepcr cur r
          have hl : ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
              εl * (Wm (disp r b) * post .C + u1 * αB) ≤ l0 * (Wmax * post .C + u1 * αB) := by
            calc ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
                  εl * (Wm (disp r b) * post .C + u1 * αB)
                ≤ ∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
                  tg cur (.leaf b) * (Wmax * post .C + u1 * αB) := by
                  refine Finset.sum_le_sum fun b _ => ?_
                  rw [hleaf]
                  exact mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_right (hWmax _) (hpost0 _)) le_rfl) hεl
              _ = (∑ b ∈ univ.filter (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0),
                  tg cur (.leaf b)) * (Wmax * post .C + u1 * αB) := by rw [Finset.sum_mul]
              _ ≤ l0 * (Wmax * post .C + u1 * αB) :=
                  mul_le_mul_of_nonneg_right (hl0 cur) ((hC0 0).trans
                    (add_le_add (mul_le_mul_of_nonneg_right (hWmax 0) (hpost0 _)) le_rfl))
          have hm : Wm (disp r mb) * post .B ≤ Wmax * post .B := mul_le_mul_of_nonneg_right (hWmax _) (hpost0 _)
          linarith
      | A1 =>
        rw [hsum cur (.A1, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) Move.step
            (fun b => αA (disp r b)) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.step b) * famValT Wm αA αB Acr Bcr u1 post (.A2, false, r, b) b = _
              rw [famValT_step _ _ _ _ _ _ _ .A2 (by decide) (by decide)]),
          hsum cur (.A1, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) Move.link
            (fun _ => αB) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.link b) * famValT Wm αA αB Acr Bcr u1 post (.B, false, b, b) b = _
              rw [famValT_root]),
          hzero cur (.A1, false, r, mb) Move.leaf (fun b h => h), add_zero]
        have hl := hlink cur
        by_cases hc : mb = cur
        · rw [hc, famValT_step _ _ _ _ _ _ _ .A1 (by decide) (by decide)]
          have hs := sum_step_tracked (D := D) (A := A0) hT αA hαA0 hT0 r cur
          have h := hA (disp r cur)
          linarith
        · show _ ≤ (if mb = cur then αA (disp r cur) else Acr)
          rw [ite_eq_right hc]
          have hs := hstepcr cur r
          have hm : Wm (disp r mb) * post .A1 ≤ Wmax * post .A1 := mul_le_mul_of_nonneg_right (hWmax _) (hpost0 _)
          linarith
      | A2 =>
        rw [hsum cur (.A2, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A0) Move.step
            (fun b => αA (disp r b)) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.step b) * famValT Wm αA αB Acr Bcr u1 post (.A2, false, r, b) b = _
              rw [famValT_step _ _ _ _ _ _ _ .A2 (by decide) (by decide)]),
          hsum cur (.A2, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) Move.link
            (fun _ => αB) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.link b) * famValT Wm αA αB Acr Bcr u1 post (.B, false, b, b) b = _
              rw [famValT_root]),
          hzero cur (.A2, false, r, mb) Move.leaf (fun b h => h), add_zero, hpA]
        have hl := hlink cur
        by_cases hc : mb = cur
        · rw [hc, famValT_step _ _ _ _ _ _ _ .A2 (by decide) (by decide)]
          have hs := sum_step_tracked (D := D) (A := A0) hT αA hαA0 hT0 r cur
          have h := hA (disp r cur)
          linarith
        · show _ ≤ (if mb = cur then αA (disp r cur) else Acr)
          rw [ite_eq_right hc]
          have hs := hstepcr cur r
          have hm : Wm (disp r mb) * post .A1 ≤ Wmax * post .A1 := mul_le_mul_of_nonneg_right (hWmax _) (hpost0 _)
          linarith
      | C =>
        rw [hzero cur (.C, false, r, mb) Move.step (fun b h => h),
          hsum cur (.C, false, r, mb) (fun b => D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A1) Move.link
            (fun _ => αB) (fun b => Iff.rfl)
            (fun b => by
              show tg cur (.link b) * famValT Wm αA αB Acr Bcr u1 post (.B, false, b, b) b = _
              rw [famValT_root]),
          hzero cur (.C, false, r, mb) Move.leaf (fun b h => h), add_zero, zero_add]
        have hl := hlink cur
        show _ ≤ Wm (disp r mb) * post .C + u1 * αB
        linarith

/-! ### The tracked family bound -/

theorem witAutT_e_nonneg (D A0 A1 Sw : ℕ) (ε : ℝ) (q : (G.Block × Bool) ⊕ St4) :
    0 ≤ (witAutT (G := G) D A0 A1 Sw ε).e q := by
  rcases q with ⟨r, f⟩ | x
  · show 0 ≤ (if f then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  · show 0 ≤ (if x = .A2 then (1 : ℝ) else 0)
    split_ifs <;> norm_num

theorem famAutT_e_nonneg (D A0 A1 : ℕ) (tg : G.Block → G.Move → ℝ) (Wm : ℤ × ℤ → ℝ)
    (q : St4 × Bool × G.Block × G.Block) : 0 ≤ (famAutT (G := G) D A0 A1 tg Wm).e q := by
  obtain ⟨x, p, r, mb⟩ := q
  cases x <;> cases p <;> norm_num [famAutT]

/-- The mark weight of the tracked witness: the value of the walk state `(r, Sw ≤ |u|∞)` at displacement `u`. -/
noncomputable def wmark (Sw : ℕ) (Ww : ℤ × ℤ → ℝ) (u : ℤ × ℤ) : ℝ := (if Sw ≤ linf u then 1 else 0) + Ww u

theorem wmark_nonneg (Sw : ℕ) {Ww : ℤ × ℤ → ℝ} (hWw0 : ∀ u, 0 ≤ Ww u) (u : ℤ × ℤ) : 0 ≤ wmark Sw Ww u :=
  add_nonneg (by split_ifs <;> norm_num) (hWw0 u)

/-- **The tracked family bound** (with the witness span read exactly): over a finite set of valid
family units from a root `r0` on which the encoding `famEnc` is injective, the weights
`ε^{(counted blocks) - 1} e^{μ |r0 - exit|_1 + s (exit_y - r0_y)}` sum to at most `F0`, given the tracked witness
factor (`witAutT` against `witValT exV Ww`) and the tracked family factor `F0` from the root (`famAutT` with the mark
weight `wmark Sw Ww`). -/
theorem fam_boundT {a0 a1 : ℕ} {ε μ s : ℝ} (hε : 0 ≤ ε) (hμ : 0 ≤ μ) (hSw : G.D - 1 + a0 < a1 + 2 - G.D)
    {exV : St4 → ℝ} {Ww : ℤ × ℤ → ℝ} (hWw0 : ∀ u, 0 ≤ Ww u)
    (hwit : ∀ (N : ℕ) (q : (G.Block × Bool) ⊕ St4) (cur : G.Block),
      (witAutT (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) ε).V N q cur ≤ witValT exV Ww q cur)
    (r0 : G.Block) {F0 : ℝ}
    (hfam : ∀ N : ℕ, (famAutT (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2g ε μ s)
      (wmark (a1 + 2 - G.D) Ww)).V N (.B, false, r0, r0) r0 ≤ F0)
    (F : Finset (G.CRoute × G.Wit))
    (hF : ∀ f ∈ F, f.1.r 0 = r0 ∧ f.1.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) ∧
      f.2.OK G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) f.1)
    (hinj : Set.InjOn famEnc (F : Set (G.CRoute × G.Wit))) :
    ∑ f ∈ F, ε ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
      Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤ F0 := by
  set mw : G.CRoute × G.Wit → List (G.Move ⊕ Unit) := fun f => markAt f.1.word (markPos f.1 f.2) with hmw
  set FA := famAutT (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2g ε μ s) (wmark (a1 + 2 - G.D) Ww) with hFA
  set WA := witAutT (G := G) G.D (G.D - 1 + a0) (G.D - 1 + a1) (a1 + 2 - G.D) ε with hWA
  -- the facts of one family unit
  have hunit : ∀ f ∈ F,
      FA.Gram (.B, false, r0, r0) r0 (mw f) ∧
      FA.wt (.B, false, r0, r0) r0 (mw f) = gwt (t2g ε μ s) r0 f.1.word *
        wmark (a1 + 2 - G.D) Ww (disp (rootFin r0 (splitMark (mw f)).1) (markBlock r0 (splitMark (mw f)).1)) ∧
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
    obtain ⟨hgram, hwt⟩ := famAutT_markAt G.D (G.D - 1 + a0) (G.D - 1 + a1) (t2g ε μ s) (wmark (a1 + 2 - G.D) Ww)
      r0 cr.word (markPos cr wt) hg hfin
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
      exact wit_runT hSw hwok ε
  -- the weight of a unit against its route word and witness word
  have hW : ∀ f ∈ F, ε ^ ((f.1.blocks ++ f.2.blocks).length - 1) *
      Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
      gwt (t2g ε μ s) r0 f.1.word * ε ^ (witWord f.2).length := by
    intro f hf
    have hend := (hunit f hf).2.2.2.1
    have hlen : (f.1.blocks ++ f.2.blocks).length - 1 = f.1.word.length + (witWord f.2).length := by
      rw [List.length_append, blocks_length, witWord_length]
      omega
    rw [hlen, pow_add, gwt_t2g, hend]
    have hb : (bl1 r0 f.1.last : ℝ) ≤ (rnorm r0 f.1.word : ℝ) := by
      have := bdl1_le_rnorm r0 f.1.word
      rw [hend] at this
      exact_mod_cast this
    have hmul : μ * (bl1 r0 f.1.last : ℝ) ≤ μ * (rnorm r0 f.1.word : ℝ) := mul_le_mul_of_nonneg_left hb hμ
    have hexp : Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) ≤
        Real.exp (μ * (rnorm r0 f.1.word : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
      Real.exp_le_exp.2 (by linarith)
    have hp1 : (0 : ℝ) ≤ ε ^ f.1.word.length := pow_nonneg hε _
    have hp2 : (0 : ℝ) ≤ ε ^ (witWord f.2).length := pow_nonneg hε _
    calc ε ^ f.1.word.length * ε ^ (witWord f.2).length *
          Real.exp (μ * (bl1 r0 f.1.last : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val))
        ≤ ε ^ f.1.word.length * ε ^ (witWord f.2).length *
          Real.exp (μ * (rnorm r0 f.1.word : ℝ) + s * ((f.1.last.2.val : ℝ) - r0.2.val)) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hp1 hp2)
      _ = _ := by ring
  refine (Finset.sum_le_sum hW).trans ?_
  -- group the units by their marked word
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image mw) (g := mw)
    (fun f hf => Finset.mem_image_of_mem mw hf)]
  have hfib : ∀ m ∈ F.image mw, ∑ f ∈ F with mw f = m, gwt (t2g ε μ s) r0 f.1.word * ε ^ (witWord f.2).length ≤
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
    have hwt : ∀ f ∈ F.filter (fun f => mw f = mw f0), ε ^ (witWord f.2).length = WA.wt q0 b0 (witWord f.2) := by
      intro f hfm
      rw [Finset.mem_filter] at hfm
      have he := (hunit f hfm.1).2.2.2.2.2
      rw [hfm.2] at he
      rw [WAut.wt_const WA (ε := ε) (fun _ _ _ => rfl), show WA.e (WA.fq q0 (witWord f.2)) = 1 from he, mul_one]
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
    have hwfib : ∑ f ∈ F with mw f = mw f0, ε ^ (witWord f.2).length ≤ wmark (a1 + 2 - G.D) Ww (disp rr b0) := by
      rw [Finset.sum_congr rfl hwt, ← Finset.sum_image hinjw]
      refine (WAut.sum_wt_le WA (fun _ _ _ => hε) (witAutT_e_nonneg _ _ _ _ _)
        (((F.filter (fun f => mw f = mw f0)).image (fun f : G.CRoute × G.Wit => witWord f.2)).sup List.length)
        q0 b0 _ ?_).trans ?_
      · intro u hu
        obtain ⟨f, hfm, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_filter] at hfm
        have hgw := (hunit f hfm.1).2.2.2.2.1
        rw [hfm.2] at hgw
        exact ⟨hgw, Finset.le_sup (f := List.length) hu⟩
      · refine (hwit _ q0 b0).trans (le_of_eq ?_)
        show (if decide (a1 + 2 - G.D ≤ G.blockDist rr b0) = true then (1 : ℝ) else 0) + Ww (disp rr b0) = _
        simp only [wmark, decide_eq_true_eq, blockDist_eq_linf]
    rw [hwt0]
    calc ∑ f ∈ F with mw f = mw f0, gwt (t2g ε μ s) r0 f.1.word * ε ^ (witWord f.2).length
        = gwt (t2g ε μ s) r0 f0.1.word * ∑ f ∈ F with mw f = mw f0, ε ^ (witWord f.2).length := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f hfm => ?_
          rw [hword f hfm]
      _ ≤ gwt (t2g ε μ s) r0 f0.1.word * wmark (a1 + 2 - G.D) Ww (disp rr b0) :=
          mul_le_mul_of_nonneg_left hwfib (gwt_nonneg (t2g_nonneg hε _ _) _ _)
  refine (Finset.sum_le_sum hfib).trans ?_
  -- the tracked family automaton
  refine (WAut.sum_wt_le FA (fun q cur t => ?_) (famAutT_e_nonneg _ _ _ _ _) ((F.image mw).sup List.length)
    (.B, false, r0, r0) r0 (F.image mw) ?_).trans (hfam _)
  · obtain ⟨x, p, r, mb⟩ := q
    rcases t with m | u
    · exact t2g_nonneg hε _ _ _ _
    · exact wmark_nonneg _ hWw0 _
  · intro m hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨(hunit f hf).1, Finset.le_sup (f := List.length) hm⟩

end S3Geom

end QECML
