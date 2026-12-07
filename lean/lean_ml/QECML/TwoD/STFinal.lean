import QECML.TwoD.STChain
import QECML.TwoD.T2ColFinal

/-!
# Stacked T2*: the T2 count with per-block levels

The T2 count with every counted block at its own level (`t2CountCol` of `T2ColFinal`), at `(D, a0, a1) = (6, 5, 16)`,
the edge columns `x < 3`, `x ≥ n - 3` at `(869/181) ε_b`, `ε_b = 3.62e-4`, metric ratio `κ ≤ 1.05`, boundary constant
`cH ≤ 1.05`, tilt `λ = 0.028`, rate `0.015`, with the transfer of `STChain` (the stacked family bound `FamBST` and the
kernel's untracked checks `KU` as hypotheses). Generated from `T2ColFinal.lean`.

* bottom routes from a start block weigh at most its after-mark value `PA ≤ 2.5831` (`bot_sum_leST`, `paMax_ST`);
* the tails weigh at most `B = 892.5` (`topBST false + 0.9071 B ≤ B`, `B_fixST`);
* `t2CountCol_leST`: `t2CountCol ≤ 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The weight of a skeleton key, each counted block at its level. -/
noncomputable def skWKST (εf : G.Block → ℝ) (k : SkKey G) : ℝ :=
  gwt (t2gG εf 0.0294 0.015) k.2.1 k.2.2.1 *
    tailWKG εf 0.028 0.0294 0.015 24.6 (endBlock k.2.1 k.2.2.1) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2

theorem skWG_eq_skWKST (εf : G.Block → ℝ) (sk : G.T2Sk) :
    skWG εf 0.028 0.0294 0.015 24.6 sk = skWKST εf (skKey sk) := by
  simp only [skWG, skWKST, skKey]
  rw [tailWG_eq_tailWKG]

/-- The after-mark values `PA` are at most `2.5831` at every class. -/
theorem paMax_ST : ∀ i : ℕ, i < 2601 → STk.paF i ≤ 2583100000000 := by
  decide +kernel

theorem valST_PA_le (b : G.Block) : valST G STk.paF b ≤ 2.5831 := by
  have h := nat_le_real (paMax_ST _ (vixB_lt b))
  unfold valST
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

/-- **Bottom routes at `κ = 869/181`**: grammar words from `A` that do not end with a link weigh at most `2.5831`. -/
theorem bot_sum_leST (hD : G.D = 6) (hU : KU) (b0 : G.Block) (R : Finset (List G.Move))
    (hR : ∀ ms ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A b0 ms ∧ ∀ m ∈ ms.getLast?, ¬ m.isLink) :
    ∑ ms ∈ R, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) b0 ms ≤ 2.5831 := by
  set e : GState → ℝ := fun X => match X with | .A => 1 | .B => 0 | .C => 1 with he
  have heq : ∀ ms ∈ R, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) b0 ms =
      gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) b0 ms * e (finalSt .A b0 ms) := by
    intro ms hms
    have hne := finalSt_ne_B .A b0 ms (fun _ => by simp) (hR ms hms).2
    have h1 : e (finalSt .A b0 ms) = 1 := by
      rw [he]
      cases h : finalSt .A b0 ms with
      | A => rfl
      | B => exact absurd h hne
      | C => rfl
    rw [h1, mul_one]
  rw [Finset.sum_congr rfl heq]
  have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG_nonneg (epsB_ST_nonneg (G := G)) 0.0294 0.015)
    (e := e) (fun X => by rw [he]; cases X <;> norm_num) (R.sup List.length) .A b0 R
    fun ms hms => ⟨(hR ms hms).1, Finset.le_sup (f := List.length) hms⟩
  have h2 := route_noB_ST hD hU (R.sup List.length) .A b0
  rw [he] at h1
  exact (h1.trans h2).trans (valST_PA_le b0)

theorem hBQST_le : hBQST ≤ 1.694146e-3 := by
  rw [hBQST_eq]
  norm_num

theorem topB_false_leST : topBST false ≤ 82.9 := by
  unfold topBST
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := Jbd_leT354
  have h2 := hBQST_le
  have h3 := Sx_leT354
  have hJ := JbdT354_nonneg
  have hB := hBQST_nonneg
  have : JbdT354 * hBQST ≤ 6767.8 * 1.694146e-3 := mul_le_mul h1 h2 hB (by norm_num)
  linarith

theorem topB_true_leST : topBST true ≤ 83.559 := by
  unfold topBST
  simp only [↓reduceIte]
  have h1 := JFbd_leT354
  have h2 := hBQST_le
  have h3 := Sx_leT354
  have hB := hBQST_nonneg
  have : JFbdT354 * hBQST ≤ 7156.5 * 1.694146e-3 := mul_le_mul h1 h2 hB (by norm_num)
  linarith

/-- The fixed point of the tail transfer at `κ = 869/181`: `topBST false + 0.9071 · 892.5 ≤ 892.5`. -/
theorem B_fixST : topBST false + 0.9071 * 892.5 ≤ 892.5 := by
  have := topB_false_leST
  linarith

/-- **The sum over skeleton keys.** -/
theorem sum_keys_leST (hD : G.D = 6) (hU : KU) (hFB : FamBST G (epsB G (869/181) 3.62e-4) (FcST G)) (X : Finset (SkKey G)) (hX : ∀ k ∈ X, SkKeyOKT354 k) :
    ∑ k ∈ X, skWKST (epsB G (869/181) 3.62e-4) k ≤ (G.nx : ℝ) * (10 * 2.5831 * 892.5 + (topBST true + 0.9592 * 892.5)) := by
  have hB0 : (0 : ℝ) ≤ 892.5 := by norm_num
  rw [← Finset.sum_filter_add_sum_filter_not X (fun k => k.1 = true), mul_add]
  refine add_le_add ?_ ?_
  · -- bf = true: start in the bottom strip, bottom route, tails with (R)
    set XT := X.filter (fun k => k.1 = true) with hXT
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => (k.2.1, k.2.2.1))
      (t := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1))) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)),
        ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKST (epsB G (869/181) 3.62e-4) k ≤ gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 * 892.5 := by
      intro p _
      have heq : ∀ k ∈ XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p), skWKST (epsB G (869/181) 3.62e-4) k =
          gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 *
            tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 (endBlock p.1 p.2) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
              k.2.2.2.2.2.2 := by
        intro k hk
        rw [← (Finset.mem_filter.1 hk).2]
        rfl
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      have hinj : Set.InjOn (fun k : SkKey G => k.2.2.2)
          ((XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p) : Finset _) : Set (SkKey G)) := by
        intro k hk k' hk' h
        have h1 := (Finset.mem_filter.1 hk).2
        have h2 := (Finset.mem_filter.1 hk').2
        have h3 := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
        have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 hk').1).2
        have e12 := h1.trans h2.symm
        simp only [Prod.mk.injEq] at e12
        exact Prod.ext (h3.trans h4.symm) (Prod.ext e12.1 (Prod.ext e12.2 h))
      rw [← Finset.sum_image (f := fun t : TailD G =>
        tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 (endBlock p.1 p.2) t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      have hg : 0 ≤ gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 :=
        gwt_nonneg (t2gG_nonneg epsB_ST_nonneg _ _) _ _
      set U := (XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p)).image (fun k : SkKey G => k.2.2.2) with hU
      have hT : ∀ t ∈ U, t.1.length ≤ U.sup (fun t : TailD G => t.1.length) ∧
          TailOKT354 false (endBlock p.1 p.2) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
        intro t ht
        refine ⟨Finset.le_sup (f := fun t : TailD G => t.1.length) ht, ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
        have hp := (Finset.mem_filter.1 hk).2
        have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
        have hbf := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
        have hok := ((hX k hkX).1 hbf).2.2.2
        rw [← hp]
        exact hok
      have htr := tail_transferST hD hFB r_ST hB0 B_fixST (U.sup (fun t : TailD G => t.1.length))
        (endBlock p.1 p.2) U hT
      exact mul_le_mul_of_nonneg_left htr hg
    calc ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKST (epsB G (869/181) 3.62e-4) k
        ≤ ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 * 892.5 :=
          Finset.sum_le_sum hfib
      _ = (∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2) * 892.5 := by
          rw [Finset.sum_mul]
      _ ≤ ((G.nx : ℝ) * 10 * 2.5831) * 892.5 := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          set P := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)) with hP
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := P.image Prod.fst)
            (fun p hp => Finset.mem_image_of_mem _ hp)]
          have hb : ∀ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 ≤ 2.5831 := by
            intro b0 _
            have heq : ∀ p ∈ P.filter (fun p => p.1 = b0), gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2 =
                gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) b0 p.2 := by
              intro p hp
              rw [(Finset.mem_filter.1 hp).2]
            rw [Finset.sum_congr rfl heq]
            have hinj : Set.InjOn (fun p : G.Block × List G.Move => p.2)
                ((P.filter (fun p => p.1 = b0) : Finset _) : Set (G.Block × List G.Move)) := by
              intro p hp p' hp' h
              exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm) h
            rw [← Finset.sum_image (f := fun ms => gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) b0 ms) hinj]
            refine bot_sum_leST hD hU b0 _ fun ms hms => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hms
            obtain ⟨hpP, hpb⟩ := Finset.mem_filter.1 hp
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hpP
            have hkX := (Finset.mem_filter.1 hk).1
            have hbf := (Finset.mem_filter.1 hk).2
            obtain ⟨-, hgram, hlast, -⟩ := (hX k hkX).1 hbf
            simp only at hpb
            rw [hpb] at hgram
            exact ⟨hgram, hlast⟩
          calc ∑ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) p.1 p.2
              ≤ ∑ _b0 ∈ P.image Prod.fst, (2.5831 : ℝ) := Finset.sum_le_sum hb
            _ = ((P.image Prod.fst).card : ℝ) * 2.5831 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((G.nx : ℝ) * 10) * 2.5831 := by
                refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                have hsub : P.image Prod.fst ⊆ univ.filter (fun b : G.Block => b.2.val ≤ 9) := by
                  intro b hb
                  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
                  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
                  have hkX := (Finset.mem_filter.1 hk).1
                  have hbf := (Finset.mem_filter.1 hk).2
                  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hX k hkX).1 hbf).1⟩
                have h1 := Finset.card_le_card hsub
                have h2 := card_strip_le (G := G) 9
                have h3 : ((P.image Prod.fst).card : ℝ) ≤ ((G.nx * (9 + 1) : ℕ) : ℝ) := by
                  exact_mod_cast h1.trans h2
                push_cast at h3
                linarith
      _ = (G.nx : ℝ) * (10 * 2.5831 * 892.5) := by ring
  · -- bf = false: start next to b₁ in row 0, no bottom route, first jump exempt
    set XF := X.filter (fun k => ¬ k.1 = true) with hXF
    have hw : ∀ k ∈ XF, skWKST (epsB G (869/181) 3.62e-4) k = tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
        k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
      intro k hk
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 hk).2
      obtain ⟨hms, -, -⟩ := (hX k (Finset.mem_filter.1 hk).1).2 hbf
      simp only [skWKST, hms, gwt, endBlock, one_mul]
    rw [Finset.sum_congr rfl hw]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => k.2.1)
      (t := XF.image (fun k : SkKey G => k.2.1)) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ b0 ∈ XF.image (fun k : SkKey G => k.2.1),
        ∑ k ∈ XF with k.2.1 = b0, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
          k.2.2.2.2.2.1 k.2.2.2.2.2.2 ≤ topBST true + 0.9592 * 892.5 := by
      intro b0 _
      have heq : ∀ k ∈ XF.filter (fun k : SkKey G => k.2.1 = b0),
          tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 =
          tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 b0 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
        intro k hk
        rw [(Finset.mem_filter.1 hk).2]
      rw [Finset.sum_congr rfl heq]
      have hinj : Set.InjOn (fun k : SkKey G => k.2.2.2)
          ((XF.filter (fun k : SkKey G => k.2.1 = b0) : Finset _) : Set (SkKey G)) := by
        intro k hk k' hk' h
        have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
        have hkX' := (Finset.mem_filter.1 (Finset.mem_filter.1 hk').1).1
        have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
        have hbf' : k'.1 = false := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hk').1).2
        have hm := ((hX k hkX).2 hbf).1
        have hm' := ((hX k' hkX').2 hbf').1
        have hb := (Finset.mem_filter.1 hk).2
        have hb' := (Finset.mem_filter.1 hk').2
        exact Prod.ext (hbf.trans hbf'.symm) (Prod.ext (hb.trans hb'.symm) (Prod.ext (hm.trans hm'.symm) h))
      rw [← Finset.sum_image (f := fun t : TailD G =>
        tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 b0 t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      refine tail_transfer_exST hD hFB r_ST hB0 B_fixST r1_ST b0 _ fun t ht => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
      have hb := (Finset.mem_filter.1 hk).2
      have hok := ((hX k hkX).2 hbf).2.2
      rw [← hb]
      exact hok
    calc ∑ b0 ∈ XF.image (fun k : SkKey G => k.2.1), ∑ k ∈ XF with k.2.1 = b0,
          tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2
        ≤ ∑ _b0 ∈ XF.image (fun k : SkKey G => k.2.1), (topBST true + 0.9592 * 892.5) := Finset.sum_le_sum hfib
      _ = ((XF.image (fun k : SkKey G => k.2.1)).card : ℝ) * (topBST true + 0.9592 * 892.5) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.nx : ℝ) * (topBST true + 0.9592 * 892.5) := by
          have htop : 0 ≤ topBST true + 0.9592 * 892.5 := by
            have h1 := mul_nonneg JFbdT354_nonneg hBQST_nonneg
            obtain ⟨hq0, hq1, -⟩ := rq_boundsT354
            have h2 : 0 ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := div_nonneg (by linarith) (by linarith)
            unfold topBST
            simp only [↓reduceIte]
            linarith
          refine mul_le_mul_of_nonneg_right ?_ htop
          have hsub : XF.image (fun k : SkKey G => k.2.1) ⊆ univ.filter (fun b : G.Block => b.2.val ≤ 0) := by
            intro b hb
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hb
            have hkX := (Finset.mem_filter.1 hk).1
            have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 hk).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, le_of_eq ((hX k hkX).2 hbf).2.1⟩
          have h1 := Finset.card_le_card hsub
          have h2 := card_strip_le (G := G) 0
          have h3 : ((XF.image (fun k : SkKey G => k.2.1)).card : ℝ) ≤ ((G.nx * (0 + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1.trans h2
          push_cast at h3
          linarith

/-- **The T2 count, from the family bound** (`(D, a0, a1) = (6, 5, 16)`, `ε_b = 3.62e-4`, metric ratio `κ ≤ 1.05`,
boundary constant `cH ≤ 1.05`): `t2Count ≤ 1.34·10⁵ n_x e^{-0.015 (n_y - 40)}`. -/
theorem t2CountCol_leST (hD : G.D = 6) (hU : KU) (hFB : FamBST G (epsB G (869/181) 3.62e-4) (FcST G)) {κ cH : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.05)
    (hcH : cH ≤ 1.05) : G.t2CountCol 5 16 κ cH (epsB G (869/181) 3.62e-4) ≤ 1.34e5 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
  unfold t2CountCol
  set sets := G.t2SkelSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) (16 + 2 - G.D) κ cH with hsets
  -- one skeleton per counted set
  let P : Finset G.Block → G.T2Sk → Prop := fun B sk =>
    sk.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) (16 + 2 - G.D) κ cH ∧ B = sk.counted.toFinset
  let χ : Finset G.Block → G.T2Sk := fun B => if h : ∃ sk, P B sk then Classical.choose h else T2Sk.default G
  have hχ : ∀ B ∈ sets, P B (χ B) := by
    intro B hB
    have h : ∃ sk, P B sk := (Finset.mem_filter.1 hB).2
    simp only [χ, dite_eq_left h]
    exact Classical.choose_spec h
  have hhs : Stage1.hs 16 = 9 := by norm_num [Stage1.hs]
  -- each set: the λ-trick
  have hone : ∀ B ∈ sets, ∏ b ∈ B, epsB G (869/181) 3.62e-4 b ≤ skWKST (epsB G (869/181) 3.62e-4) (skKey (χ B)) *
      Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
    intro B hB
    obtain ⟨hok, hBeq⟩ := hχ B hB
    have hnd : (χ B).counted.Nodup := by
      have hpw := hok.2.2.2.2.2.2
      refine hpw.imp fun {b b'} h hbb => ?_
      rw [hbb, G.blockDist_self] at h
      omega
    have hprod : ∏ b ∈ B, epsB G (869/181) 3.62e-4 b = ((χ B).counted.map (epsB G (869/181) 3.62e-4)).prod := by
      have h0 : ∏ b ∈ (χ B).counted.toFinset, epsB G (869/181) 3.62e-4 b = ((χ B).counted.map (epsB G (869/181) 3.62e-4)).prod :=
        List.prod_toFinset _ hnd
      rw [← h0, ← hBeq]
    have h := skel_trickG (χ B) hok (εf := epsB G (869/181) 3.62e-4) epsB_ST_nonneg (lam := 0.028) (s := 0.015) (kb := 1.05)
      (cb := 1.05) (by norm_num) (by norm_num) hκ0 hκ hcH
    have e1 : (0.028 : ℝ) * 1.05 = 0.0294 := by norm_num
    have e2 : 2 * ((G.D : ℕ) : ℝ) * (1 + 1.05) = 24.6 := by rw [hD]; norm_num
    have e3 : (0.028 : ℝ) * (2 * ((G.D : ℕ) : ℝ) + 1.05 * ((G.D : ℕ) : ℝ) + 1.05 * ((Stage1.hs 16 : ℕ) : ℝ) +
        1.05 * (((Stage1.hs 16 : ℕ) : ℝ) + ((G.D - 1 + 16 : ℕ) : ℝ) + 1) + 1.05) = 0.028 * 61.35 := by
      rw [hD, hhs]
      norm_num
    have e4 : -0.015 * ((G.ny : ℝ) - (2 * ((Stage1.hs 16 : ℕ) : ℝ) + ((G.D - 1 + 16 : ℕ) : ℝ) + 1)) =
        -0.015 * ((G.ny : ℝ) - 40) := by
      rw [hD, hhs]
      norm_num
    rw [e1, e2, e3, e4, skWG_eq_skWKST] at h
    rw [hprod]
    exact h
  -- the sum over sets as a sum over keys
  have hinj : Set.InjOn (fun B => skKey (χ B)) (sets : Set (Finset G.Block)) := by
    intro B hB B' hB' h
    obtain ⟨-, hBeq⟩ := hχ B hB
    obtain ⟨-, hBeq'⟩ := hχ B' hB'
    simp only at h
    rw [hBeq, hBeq', counted_eq_countedK, counted_eq_countedK, h]
  have hkeys : ∀ k ∈ sets.image (fun B => skKey (χ B)), SkKeyOKT354 k := by
    intro k hk
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hk
    exact skKeyOK_ofT354 hD (χ B) (hχ B hB).1
  have hsum := sum_keys_leST hD hU hFB _ hkeys
  rw [Finset.sum_image (f := skWKST (epsB G (869/181) 3.62e-4)) hinj] at hsum
  have hE := exp_ends_leT354
  have hT := topB_true_leST
  have he0 : 0 ≤ Real.exp (0.028 * 61.35) := (Real.exp_pos _).le
  have hf0 : 0 ≤ Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := (Real.exp_pos _).le
  have hnx : (0 : ℝ) ≤ G.nx := Nat.cast_nonneg _
  calc ∑ B ∈ sets, ∏ b ∈ B, epsB G (869/181) 3.62e-4 b
      ≤ ∑ B ∈ sets, skWKST (epsB G (869/181) 3.62e-4) (skKey (χ B)) * Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) :=
        Finset.sum_le_sum hone
    _ = (∑ B ∈ sets, skWKST (epsB G (869/181) 3.62e-4) (skKey (χ B))) * (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => by ring
    _ ≤ ((G.nx : ℝ) * (10 * 2.5831 * 892.5 + (topBST true + 0.9592 * 892.5))) *
          (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg he0 hf0)
    _ ≤ 1.34e5 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
        have h1 : (G.nx : ℝ) * (10 * 2.5831 * 892.5 + (topBST true + 0.9592 * 892.5)) ≤ (G.nx : ℝ) * 23993.9 := by
          refine mul_le_mul_of_nonneg_left ?_ hnx
          linarith
        have h2 : Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) ≤
            5.5723 * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := mul_le_mul_of_nonneg_right hE hf0
        have h3 : 0 ≤ (G.nx : ℝ) * (10 * 2.5831 * 892.5 + (topBST true + 0.9592 * 892.5)) := by
          refine mul_nonneg hnx ?_
          have := mul_nonneg JFbdT354_nonneg hBQST_nonneg
          obtain ⟨hq0, hq1, -⟩ := rq_boundsT354
          have : 0 ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := div_nonneg (by linarith) (by linarith)
          unfold topBST
          simp only [↓reduceIte]
          linarith
        calc ((G.nx : ℝ) * (10 * 2.5831 * 892.5 + (topBST true + 0.9592 * 892.5))) *
              (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)))
            ≤ ((G.nx : ℝ) * 23993.9) * (5.5723 * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
              mul_le_mul h1 h2 (mul_nonneg he0 hf0) (mul_nonneg hnx (by norm_num))
          _ ≤ 1.34e5 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by nlinarith

end S3Geom

end QECML
