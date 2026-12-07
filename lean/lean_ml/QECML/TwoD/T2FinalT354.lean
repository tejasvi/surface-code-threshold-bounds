import QECML.TwoD.T2Final
import QECML.TwoD.T2AssembleT354
import QECML.TwoD.T2FinalK2

/-!
# The T2 summation at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`: numbers and the T2 count

`QECML.TwoD.T2Final` at `ε = 3.54e-4`, `s = 0.015` (skeleton keys as in `T2Final`).

* Numbers: `JbdT354 ≤ 6767.8`, `JFbdT354 ≤ 7156.5`, `Sx ≤ 71.434`, `e^{0.028 · 24.6} ≤ 1.9914`,
  `e^{0.028 · 61.35} ≤ 5.5723`, `topBT354 false ≤ 81.959`, `topBT354 true ≤ 82.563`; transfer ratios `r = 0.7401`,
  `r1 = 0.7826` and the fixed point `B = 315.38`.
* `sum_keys_leT354`: over valid skeleton keys, the weights sum to at most `n_x (10 · 1.9543 · B + topBT354 true + r1 · B)`,
  given the family bound `FamBT354 G 0.15512`.
* `t2Count_leT354`: `t2Count ≤ 3.7·10⁴ n_x e^{-0.015 (n_y - 40)}` at `κ ≤ 1.05`, `cH ≤ 1.05`.
-/


open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

theorem Jbd_leT354 : JbdT354 ≤ 6767.8 := by
  unfold JbdT354
  rw [box_sum_eq11]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [qUpT354, qpUpT354, qmUpT354]

theorem exp_ends_baseT354 : Real.exp 0.42945 ≤ 1.536413 := by
  have h := Real.exp_bound (x := 0.42945) (by norm_num [abs_of_pos]) (n := 12) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  linarith [h.1, h.2]

theorem exp_ends_leT354 : Real.exp (0.028 * 61.35) ≤ 5.5723 := by
  rw [show (0.028 : ℝ) * 61.35 = (4 : ℕ) * 0.42945 by norm_num, Real.exp_nat_mul]
  have h0 : 0 ≤ Real.exp 0.42945 := (Real.exp_pos _).le
  calc Real.exp 0.42945 ^ 4 ≤ 1.536413 ^ 4 := pow_le_pow_left₀ h0 exp_ends_baseT354 4
    _ ≤ 5.5723 := by norm_num

theorem Sx_leT354 : (1 + (qUpT354 : ℝ)) / (1 - qUpT354) ≤ 71.434 := by
  norm_num [qUpT354]

theorem JFbd_leT354 : JFbdT354 ≤ 7156.5 := by
  norm_num [JFbdT354, qUpT354, qpUpT354, qmUpT354]

theorem exp_off_leT354 : Real.exp (0.028 * 24.6) ≤ 1.9914 := by
  have h := Real.exp_bound (x := 0.028 * 24.6) (by norm_num [abs_of_pos]) (n := 12) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos] at h
  rw [abs_le] at h
  norm_num
  linarith [h.1, h.2]

theorem topB_false_leT354 : topBT354 false ≤ 81.959 := by
  unfold topBT354
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := Jbd_leT354
  have h2 := Sx_leT354
  linarith

theorem topB_true_leT354 : topBT354 true ≤ 82.563 := by
  unfold topBT354
  simp only [↓reduceIte]
  have h1 := JFbd_leT354
  have h2 := Sx_leT354
  linarith

theorem r_leT354 : JbdT354 * Real.exp (0.028 * 24.6) * 3.54e-4 * 0.15512 ≤ 0.7401 := by
  have h1 := Jbd_leT354
  have h2 := exp_off_leT354
  have h0 := JbdT354_nonneg
  have he := (Real.exp_pos (0.028 * 24.6)).le
  calc JbdT354 * Real.exp (0.028 * 24.6) * 3.54e-4 * 0.15512 ≤ 6767.8 * 1.9914 * 3.54e-4 * 0.15512 := by
        have := mul_le_mul h1 h2 he (by norm_num)
        nlinarith
    _ ≤ 0.7401 := by norm_num

theorem r1_leT354 : JFbdT354 * Real.exp (0.028 * 24.6) * 3.54e-4 * 0.15512 ≤ 0.7826 := by
  have h1 := JFbd_leT354
  have h2 := exp_off_leT354
  have h0 := JFbdT354_nonneg
  have he := (Real.exp_pos (0.028 * 24.6)).le
  calc JFbdT354 * Real.exp (0.028 * 24.6) * 3.54e-4 * 0.15512 ≤ 7156.5 * 1.9914 * 3.54e-4 * 0.15512 := by
        have := mul_le_mul h1 h2 he (by norm_num)
        nlinarith
    _ ≤ 0.7826 := by norm_num

theorem B_fixT354 : topBT354 false + 0.7401 * 315.38 ≤ 315.38 := by
  have := topB_false_leT354
  linarith

/-- The weight of a skeleton key. -/
noncomputable def skWKT354 (k : SkKey G) : ℝ :=
  gwt (t2g 3.54e-4 0.0294 0.015) k.2.1 k.2.2.1 *
    tailWK 3.54e-4 0.028 0.0294 0.015 24.6 (endBlock k.2.1 k.2.2.1) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2

theorem skW_eq_skWKT354 (sk : G.T2Sk) :
    skW 3.54e-4 0.028 0.0294 0.015 24.6 sk = skWKT354 (skKey sk) := by
  simp only [skW, skWKT354, skKey]
  rw [tailW_eq_tailWK]

/-- The validity of a skeleton key. -/
def SkKeyOKT354 (k : SkKey G) : Prop :=
  (k.1 = true → k.2.1.2.val ≤ 9 ∧ GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A k.2.1 k.2.2.1 ∧
      (∀ m ∈ k.2.2.1.getLast?, ¬ m.isLink) ∧
      TailOKT354 false (endBlock k.2.1 k.2.2.1) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2) ∧
  (k.1 = false → k.2.2.1 = [] ∧ k.2.1.2.val = 0 ∧
      TailOKT354 true k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2)

/-- **The sum over skeleton keys.** -/
theorem sum_keys_leT354 (hD : G.D = 6) (hFB : FamBT354 G 0.15512) (X : Finset (SkKey G)) (hX : ∀ k ∈ X, SkKeyOKT354 k) :
    ∑ k ∈ X, skWKT354 k ≤ (G.nx : ℝ) * (10 * 1.9543 * 315.38 + (topBT354 true + 0.7826 * 315.38)) := by
  have hF0 : (0 : ℝ) ≤ 0.15512 := by norm_num
  have hB0 : (0 : ℝ) ≤ 315.38 := by norm_num
  rw [← Finset.sum_filter_add_sum_filter_not X (fun k => k.1 = true), mul_add]
  refine add_le_add ?_ ?_
  · -- bf = true: start in the bottom strip, bottom route, tails with (R)
    set XT := X.filter (fun k => k.1 = true) with hXT
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => (k.2.1, k.2.2.1))
      (t := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1))) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)),
        ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKT354 k ≤ gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 * 315.38 := by
      intro p _
      have heq : ∀ k ∈ XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p), skWKT354 k =
          gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 *
            tailWK 3.54e-4 0.028 0.0294 0.015 24.6 (endBlock p.1 p.2) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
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
        tailWK 3.54e-4 0.028 0.0294 0.015 24.6 (endBlock p.1 p.2) t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      have hg : 0 ≤ gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 :=
        gwt_nonneg (t2g_nonneg (ε := 3.54e-4) (by norm_num) _ _) _ _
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
      have htr := tail_transferT354 hD hF0 hFB r_leT354 hB0 B_fixT354 (U.sup (fun t : TailD G => t.1.length))
        (endBlock p.1 p.2) U hT
      exact mul_le_mul_of_nonneg_left htr hg
    calc ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKT354 k
        ≤ ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 * 315.38 :=
          Finset.sum_le_sum hfib
      _ = (∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2) * 315.38 := by
          rw [Finset.sum_mul]
      _ ≤ ((G.nx : ℝ) * 10 * 1.9543) * 315.38 := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          set P := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)) with hP
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := P.image Prod.fst)
            (fun p hp => Finset.mem_image_of_mem _ hp)]
          have hb : ∀ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 ≤ 1.9543 := by
            intro b0 _
            have heq : ∀ p ∈ P.filter (fun p => p.1 = b0), gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2 =
                gwt (t2g 3.54e-4 0.0294 0.015) b0 p.2 := by
              intro p hp
              rw [(Finset.mem_filter.1 hp).2]
            rw [Finset.sum_congr rfl heq]
            have hinj : Set.InjOn (fun p : G.Block × List G.Move => p.2)
                ((P.filter (fun p => p.1 = b0) : Finset _) : Set (G.Block × List G.Move)) := by
              intro p hp p' hp' h
              exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm) h
            rw [← Finset.sum_image (f := fun ms => gwt (t2g 3.54e-4 0.0294 0.015) b0 ms) hinj]
            refine bot_sum_leT354 hD b0 _ fun ms hms => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hms
            obtain ⟨hpP, hpb⟩ := Finset.mem_filter.1 hp
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hpP
            have hkX := (Finset.mem_filter.1 hk).1
            have hbf := (Finset.mem_filter.1 hk).2
            obtain ⟨-, hgram, hlast, -⟩ := (hX k hkX).1 hbf
            simp only at hpb
            rw [hpb] at hgram
            exact ⟨hgram, hlast⟩
          calc ∑ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2g 3.54e-4 0.0294 0.015) p.1 p.2
              ≤ ∑ _b0 ∈ P.image Prod.fst, (1.9543 : ℝ) := Finset.sum_le_sum hb
            _ = ((P.image Prod.fst).card : ℝ) * 1.9543 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((G.nx : ℝ) * 10) * 1.9543 := by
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
      _ = (G.nx : ℝ) * (10 * 1.9543 * 315.38) := by ring
  · -- bf = false: start next to b₁ in row 0, no bottom route, first jump exempt
    set XF := X.filter (fun k => ¬ k.1 = true) with hXF
    have hw : ∀ k ∈ XF, skWKT354 k = tailWK 3.54e-4 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
        k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
      intro k hk
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 hk).2
      obtain ⟨hms, -, -⟩ := (hX k (Finset.mem_filter.1 hk).1).2 hbf
      simp only [skWKT354, hms, gwt, endBlock, one_mul]
    rw [Finset.sum_congr rfl hw]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => k.2.1)
      (t := XF.image (fun k : SkKey G => k.2.1)) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ b0 ∈ XF.image (fun k : SkKey G => k.2.1),
        ∑ k ∈ XF with k.2.1 = b0, tailWK 3.54e-4 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
          k.2.2.2.2.2.1 k.2.2.2.2.2.2 ≤ topBT354 true + 0.7826 * 315.38 := by
      intro b0 _
      have heq : ∀ k ∈ XF.filter (fun k : SkKey G => k.2.1 = b0),
          tailWK 3.54e-4 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 =
          tailWK 3.54e-4 0.028 0.0294 0.015 24.6 b0 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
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
        tailWK 3.54e-4 0.028 0.0294 0.015 24.6 b0 t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      refine tail_transfer_exT354 hD hF0 hFB r_leT354 hB0 B_fixT354 r1_leT354 b0 _ fun t ht => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
      have hb := (Finset.mem_filter.1 hk).2
      have hok := ((hX k hkX).2 hbf).2.2
      rw [← hb]
      exact hok
    calc ∑ b0 ∈ XF.image (fun k : SkKey G => k.2.1), ∑ k ∈ XF with k.2.1 = b0,
          tailWK 3.54e-4 0.028 0.0294 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2
        ≤ ∑ _b0 ∈ XF.image (fun k : SkKey G => k.2.1), (topBT354 true + 0.7826 * 315.38) := Finset.sum_le_sum hfib
      _ = ((XF.image (fun k : SkKey G => k.2.1)).card : ℝ) * (topBT354 true + 0.7826 * 315.38) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.nx : ℝ) * (topBT354 true + 0.7826 * 315.38) := by
          have htop : 0 ≤ topBT354 true + 0.7826 * 315.38 := by
            unfold topBT354
            have := JFbdT354_nonneg
            obtain ⟨hq0, hq1, -⟩ := rq_boundsT354
            have : 0 ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := div_nonneg (by linarith) (by linarith)
            simp only [↓reduceIte]
            positivity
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

/-- The key of a valid skeleton is a valid key. -/
theorem skKeyOK_ofT354 (hD : G.D = 6) {κ cH : ℝ} (sk : G.T2Sk)
    (hok : sk.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) (16 + 2 - G.D) κ cH) : SkKeyOKT354 (skKey sk) := by
  obtain ⟨⟨hb0, hmv, hgr, hhd, hlast, -, hbf⟩, hfam, ⟨-, hmvt, hgrt, hhdt, -, -, -, htf⟩, hR, -, -, -⟩ := hok
  have hhs : Stage1.hs 16 = 9 := by norm_num [Stage1.hs]
  have htop : sk.tf = true → GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A sk.et sk.mst := fun _ =>
    gram_of_moves sk.mst .A sk.et hmvt hgrt fun m hm => hhdt m hm
  have hfam' : ∀ f ∈ sk.fams, f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧
      f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1 := fun f hf => ⟨(hfam f hf).1, (hfam f hf).2.1⟩
  refine ⟨fun h => ⟨?_, ?_, hlast, ?_⟩, fun h => ⟨(hbf h).1, (hbf h).2, ?_⟩⟩
  · rw [← hhs]
    exact hb0
  · exact gram_of_moves sk.ms0 .A sk.b0 hmv hgr fun m hm => hhd m hm
  · refine tailOK_ofT354 hD sk.et sk.mst sk.tf htop htf sk.fams false _ hfam' fun i hi _ htf' => ?_
    exact hR i hi (Or.inl h) htf'
  · have hσ : endBlock sk.b0 sk.ms0 = sk.b0 := by rw [(hbf h).1]; rfl
    have := tailOK_ofT354 hD sk.et sk.mst sk.tf htop htf sk.fams true (endBlock sk.b0 sk.ms0) hfam'
      fun i hi hi0 htf' => hR i hi (by
        rcases hi0 with h0 | h0
        · exact absurd h0 (by simp)
        · exact Or.inr h0) htf'
    rw [hσ] at this
    exact this

/-- **The T2 count, from the family bound** (`(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`, metric ratio `κ ≤ 1.05`,
boundary constant `cH ≤ 1.05`): `t2Count ≤ 3.7·10⁴ n_x e^{-0.015 (n_y - 40)}`. -/
theorem t2Count_leT354 (hD : G.D = 6) (hFB : FamBT354 G 0.15512) {κ cH : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.05)
    (hcH : cH ≤ 1.05) : G.t2Count 5 16 κ cH 3.54e-4 ≤ 3.7e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
  unfold t2Count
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
  have hone : ∀ B ∈ sets, (3.54e-4 : ℝ) ^ B.card ≤ skWKT354 (skKey (χ B)) * Real.exp (0.028 * 61.35) *
      Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
    intro B hB
    obtain ⟨hok, hBeq⟩ := hχ B hB
    have hnd : (χ B).counted.Nodup := by
      have hpw := hok.2.2.2.2.2.2
      refine hpw.imp fun {b b'} h hbb => ?_
      rw [hbb, G.blockDist_self] at h
      omega
    have hcard : B.card = (χ B).counted.length := by
      calc B.card = ((χ B).counted.toFinset).card := by rw [← hBeq]
        _ = (χ B).counted.length := List.toFinset_card_of_nodup hnd
    have h := skel_trick (χ B) hok (ε := 3.54e-4) (lam := 0.028) (s := 0.015) (kb := 1.05) (cb := 1.05)
      (by norm_num) (by norm_num) (by norm_num) hκ0 hκ hcH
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
    rw [e1, e2, e3, e4, skW_eq_skWKT354] at h
    rw [hcard]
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
  have hsum := sum_keys_leT354 hD hFB _ hkeys
  rw [Finset.sum_image (f := skWKT354) hinj] at hsum
  have hE := exp_ends_leT354
  have hT := topB_true_leT354
  have he0 : 0 ≤ Real.exp (0.028 * 61.35) := (Real.exp_pos _).le
  have hf0 : 0 ≤ Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := (Real.exp_pos _).le
  have hnx : (0 : ℝ) ≤ G.nx := Nat.cast_nonneg _
  calc ∑ B ∈ sets, (3.54e-4 : ℝ) ^ B.card
      ≤ ∑ B ∈ sets, skWKT354 (skKey (χ B)) * Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) :=
        Finset.sum_le_sum hone
    _ = (∑ B ∈ sets, skWKT354 (skKey (χ B))) * (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => by ring
    _ ≤ ((G.nx : ℝ) * (10 * 1.9543 * 315.38 + (topBT354 true + 0.7826 * 315.38))) *
          (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg he0 hf0)
    _ ≤ 3.7e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
        have h1 : (G.nx : ℝ) * (10 * 1.9543 * 315.38 + (topBT354 true + 0.7826 * 315.38)) ≤ (G.nx : ℝ) * 6492.9 := by
          refine mul_le_mul_of_nonneg_left ?_ hnx
          linarith
        have h2 : Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) ≤
            5.5723 * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := mul_le_mul_of_nonneg_right hE hf0
        have h3 : 0 ≤ (G.nx : ℝ) * (10 * 1.9543 * 315.38 + (topBT354 true + 0.7826 * 315.38)) := by
          refine mul_nonneg hnx ?_
          have := topB_true_leT354
          unfold topBT354
          have := JFbdT354_nonneg
          obtain ⟨hq0, hq1, -⟩ := rq_boundsT354
          have : 0 ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := div_nonneg (by linarith) (by linarith)
          simp only [↓reduceIte]
          positivity
        calc ((G.nx : ℝ) * (10 * 1.9543 * 315.38 + (topBT354 true + 0.7826 * 315.38))) *
              (Real.exp (0.028 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)))
            ≤ ((G.nx : ℝ) * 6492.9) * (5.5723 * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
              mul_le_mul h1 h2 (mul_nonneg he0 hf0) (mul_nonneg hnx (by norm_num))
          _ ≤ 3.7e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by nlinarith

end S3Geom

end QECML
