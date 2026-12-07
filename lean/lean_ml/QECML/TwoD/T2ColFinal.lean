import QECML.TwoD.T2ColChain
import QECML.TwoD.T2FinalE329

/-!
# Type-dependent levels: the T2 count at `κ = 3`

The T2 count with every counted block at its own level (`t2CountCol`: `Π_{b ∈ B} εf(b)` in place of `ε^{|B|}`), at
`(D, a0, a1) = (6, 5, 16)`, the edge columns `x < 3`, `x ≥ n - 3` at `3 ε_b`, `ε_b = 3.29e-4`, metric ratio
`κ ≤ 1.05`, boundary constant `cH ≤ 1.05`, rate `0.015` (`T2FinalE329` with the transfer of `T2ColChain`):

* bottom routes from a start block weigh at most its after-mark value `PA ≤ 1.9052` (`bot_sum_leTE`, `paMax_TE`);
* the tails weigh at most `B = 322.2` (`topBTE false + 0.7697 B ≤ B`, `B_fixTE`);
* `t2CountCol_leTE`: `t2CountCol ≤ 4.09·10⁴ n_x e^{-0.015 (n_y - 40)}` (uniform `ε = 3.29e-4`: `3.8·10⁴`).
-/

open Finset Classical

namespace QECML

namespace S3Geom

/-- **The T2 count with per-block levels**: the counted-block sets of valid T2 skeletons, each weighted by the
product of the levels of its blocks. -/
noncomputable def t2CountCol (G : S3Geom) (a0 a1 : ℕ) (κ cH : ℝ) (εf : G.Block → ℝ) : ℝ :=
  ∑ B ∈ G.t2SkelSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (Stage1.hs a1) (a1 + 2 - G.D) κ cH, ∏ b ∈ B, εf b

variable {G : S3Geom}

/-- The weight of a skeleton key, each counted block at its level. -/
noncomputable def skWKG (εf : G.Block → ℝ) (k : SkKey G) : ℝ :=
  gwt (t2gG εf 0.0315 0.015) k.2.1 k.2.2.1 *
    tailWKG εf 0.03 0.0315 0.015 24.6 (endBlock k.2.1 k.2.2.1) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2

theorem skWG_eq_skWKG (εf : G.Block → ℝ) (sk : G.T2Sk) :
    skWG εf 0.03 0.0315 0.015 24.6 sk = skWKG εf (skKey sk) := by
  simp only [skWG, skWKG, skKey]
  rw [tailWG_eq_tailWKG]

/-- The after-mark values are at most `1.9052` at every class. -/
theorem paMax_TE : ∀ i : ℕ, i < 961 → lkTE tabPATE i ≤ 1905200000000000 := by
  decide +kernel

theorem valTE_PA_le (b : G.Block) : valTE G tabPATE b ≤ 1.9052 := by
  have hi : clsTE G.nx b.1.val < 961 := by
    unfold clsTE nixTE
    omega
  have h := nat_le_real (paMax_TE _ hi)
  unfold valTE
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

/-- **Bottom routes at `κ = 3`**: grammar words from `A` that do not end with a link weigh at most `1.9052`. -/
theorem bot_sum_leTE (hD : G.D = 6) (b0 : G.Block) (R : Finset (List G.Move))
    (hR : ∀ ms ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A b0 ms ∧ ∀ m ∈ ms.getLast?, ¬ m.isLink) :
    ∑ ms ∈ R, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) b0 ms ≤ 1.9052 := by
  set e : GState → ℝ := fun X => match X with | .A => 1 | .B => 0 | .C => 1 with he
  have heq : ∀ ms ∈ R, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) b0 ms =
      gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) b0 ms * e (finalSt .A b0 ms) := by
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
  have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG_nonneg (epsB3_nonneg (G := G)) 0.0315 0.015)
    (e := e) (fun X => by rw [he]; cases X <;> norm_num) (R.sup List.length) .A b0 R
    fun ms hms => ⟨(hR ms hms).1, Finset.le_sup (f := List.length) hms⟩
  have h2 := route_noB_TE hD (R.sup List.length) .A b0
  rw [he] at h1
  exact (h1.trans h2).trans (valTE_PA_le b0)

theorem hBQTE_le : hBQTE ≤ 1.352585e-3 := by
  have h : hBNG (lkTE tabQATE) ≤ 1352585000000000000 := by decide +kernel
  have h' := nat_le_real h
  unfold hBQTE hBG
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h' ⊢
  linarith

theorem topB_false_leTE : topBTE false ≤ 74.175 := by
  unfold topBTE
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := Jbd_leE329
  have h2 := hBQTE_le
  have h3 := Sx_leE329
  have hJ := JbdE329_nonneg
  have hB := hBQTE_nonneg
  have : JbdE329 * hBQTE ≤ 5546.4 * 1.352585e-3 := mul_le_mul h1 h2 hB (by norm_num)
  linarith

theorem topB_true_leTE : topBTE true ≤ 74.689 := by
  unfold topBTE
  simp only [↓reduceIte]
  have h1 := JFbd_leE329
  have h2 := hBQTE_le
  have h3 := Sx_leE329
  have hB := hBQTE_nonneg
  have : JFbdE329 * hBQTE ≤ 5926.8 * 1.352585e-3 := mul_le_mul h1 h2 hB (by norm_num)
  linarith

/-- The fixed point of the tail transfer at `κ = 3`: `topBTE false + 0.7697 · 322.2 ≤ 322.2`. -/
theorem B_fixTE : topBTE false + 0.7697 * 322.2 ≤ 322.2 := by
  have := topB_false_leTE
  linarith

/-- **The sum over skeleton keys.** -/
theorem sum_keys_leTE (hD : G.D = 6) (X : Finset (SkKey G)) (hX : ∀ k ∈ X, SkKeyOKE329 k) :
    ∑ k ∈ X, skWKG (epsB G 3 3.29e-4) k ≤ (G.nx : ℝ) * (10 * 1.9052 * 322.2 + (topBTE true + 0.8225 * 322.2)) := by
  have hB0 : (0 : ℝ) ≤ 322.2 := by norm_num
  rw [← Finset.sum_filter_add_sum_filter_not X (fun k => k.1 = true), mul_add]
  refine add_le_add ?_ ?_
  · -- bf = true: start in the bottom strip, bottom route, tails with (R)
    set XT := X.filter (fun k => k.1 = true) with hXT
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => (k.2.1, k.2.2.1))
      (t := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1))) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)),
        ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKG (epsB G 3 3.29e-4) k ≤ gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 * 322.2 := by
      intro p _
      have heq : ∀ k ∈ XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p), skWKG (epsB G 3 3.29e-4) k =
          gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 *
            tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 (endBlock p.1 p.2) k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1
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
        tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 (endBlock p.1 p.2) t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      have hg : 0 ≤ gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 :=
        gwt_nonneg (t2gG_nonneg epsB3_nonneg _ _) _ _
      set U := (XT.filter (fun k : SkKey G => (k.2.1, k.2.2.1) = p)).image (fun k : SkKey G => k.2.2.2) with hU
      have hT : ∀ t ∈ U, t.1.length ≤ U.sup (fun t : TailD G => t.1.length) ∧
          TailOKE329 false (endBlock p.1 p.2) t.1 t.2.1 t.2.2.1 t.2.2.2 := by
        intro t ht
        refine ⟨Finset.le_sup (f := fun t : TailD G => t.1.length) ht, ?_⟩
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
        have hp := (Finset.mem_filter.1 hk).2
        have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
        have hbf := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
        have hok := ((hX k hkX).1 hbf).2.2.2
        rw [← hp]
        exact hok
      have htr := tail_transferTE hD r_TE hB0 B_fixTE (U.sup (fun t : TailD G => t.1.length))
        (endBlock p.1 p.2) U hT
      exact mul_le_mul_of_nonneg_left htr hg
    calc ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), ∑ k ∈ XT with (k.2.1, k.2.2.1) = p, skWKG (epsB G 3 3.29e-4) k
        ≤ ∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 * 322.2 :=
          Finset.sum_le_sum hfib
      _ = (∑ p ∈ XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)), gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2) * 322.2 := by
          rw [Finset.sum_mul]
      _ ≤ ((G.nx : ℝ) * 10 * 1.9052) * 322.2 := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          set P := XT.image (fun k : SkKey G => (k.2.1, k.2.2.1)) with hP
          rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := P.image Prod.fst)
            (fun p hp => Finset.mem_image_of_mem _ hp)]
          have hb : ∀ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 ≤ 1.9052 := by
            intro b0 _
            have heq : ∀ p ∈ P.filter (fun p => p.1 = b0), gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2 =
                gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) b0 p.2 := by
              intro p hp
              rw [(Finset.mem_filter.1 hp).2]
            rw [Finset.sum_congr rfl heq]
            have hinj : Set.InjOn (fun p : G.Block × List G.Move => p.2)
                ((P.filter (fun p => p.1 = b0) : Finset _) : Set (G.Block × List G.Move)) := by
              intro p hp p' hp' h
              exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm) h
            rw [← Finset.sum_image (f := fun ms => gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) b0 ms) hinj]
            refine bot_sum_leTE hD b0 _ fun ms hms => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hms
            obtain ⟨hpP, hpb⟩ := Finset.mem_filter.1 hp
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hpP
            have hkX := (Finset.mem_filter.1 hk).1
            have hbf := (Finset.mem_filter.1 hk).2
            obtain ⟨-, hgram, hlast, -⟩ := (hX k hkX).1 hbf
            simp only at hpb
            rw [hpb] at hgram
            exact ⟨hgram, hlast⟩
          calc ∑ b0 ∈ P.image Prod.fst, ∑ p ∈ P with p.1 = b0, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) p.1 p.2
              ≤ ∑ _b0 ∈ P.image Prod.fst, (1.9052 : ℝ) := Finset.sum_le_sum hb
            _ = ((P.image Prod.fst).card : ℝ) * 1.9052 := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((G.nx : ℝ) * 10) * 1.9052 := by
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
      _ = (G.nx : ℝ) * (10 * 1.9052 * 322.2) := by ring
  · -- bf = false: start next to b₁ in row 0, no bottom route, first jump exempt
    set XF := X.filter (fun k => ¬ k.1 = true) with hXF
    have hw : ∀ k ∈ XF, skWKG (epsB G 3 3.29e-4) k = tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
        k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
      intro k hk
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 hk).2
      obtain ⟨hms, -, -⟩ := (hX k (Finset.mem_filter.1 hk).1).2 hbf
      simp only [skWKG, hms, gwt, endBlock, one_mul]
    rw [Finset.sum_congr rfl hw]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : SkKey G => k.2.1)
      (t := XF.image (fun k : SkKey G => k.2.1)) (fun k hk => Finset.mem_image_of_mem _ hk)]
    have hfib : ∀ b0 ∈ XF.image (fun k : SkKey G => k.2.1),
        ∑ k ∈ XF with k.2.1 = b0, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1
          k.2.2.2.2.2.1 k.2.2.2.2.2.2 ≤ topBTE true + 0.8225 * 322.2 := by
      intro b0 _
      have heq : ∀ k ∈ XF.filter (fun k : SkKey G => k.2.1 = b0),
          tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 =
          tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 b0 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2 := by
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
        tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 b0 t.1 t.2.1 t.2.2.1 t.2.2.2) hinj]
      refine tail_transfer_exTE hD r_TE hB0 B_fixTE r1_TE b0 _ fun t ht => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      have hkX := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
      have hbf : k.1 = false := by simpa using (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2
      have hb := (Finset.mem_filter.1 hk).2
      have hok := ((hX k hkX).2 hbf).2.2
      rw [← hb]
      exact hok
    calc ∑ b0 ∈ XF.image (fun k : SkKey G => k.2.1), ∑ k ∈ XF with k.2.1 = b0,
          tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.1 k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2
        ≤ ∑ _b0 ∈ XF.image (fun k : SkKey G => k.2.1), (topBTE true + 0.8225 * 322.2) := Finset.sum_le_sum hfib
      _ = ((XF.image (fun k : SkKey G => k.2.1)).card : ℝ) * (topBTE true + 0.8225 * 322.2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.nx : ℝ) * (topBTE true + 0.8225 * 322.2) := by
          have htop : 0 ≤ topBTE true + 0.8225 * 322.2 := by
            have h1 := mul_nonneg JFbdE329_nonneg hBQTE_nonneg
            obtain ⟨hq0, hq1, -⟩ := rq_boundsE329
            have h2 : 0 ≤ (1 + (qUpE329 : ℝ)) / (1 - qUpE329) := div_nonneg (by linarith) (by linarith)
            unfold topBTE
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

/-- **The T2 count, from the family bound** (`(D, a0, a1) = (6, 5, 16)`, `ε = 3.29e-4`, metric ratio `κ ≤ 1.05`,
boundary constant `cH ≤ 1.05`): `t2Count ≤ 3.8·10⁴ n_x e^{-0.015 (n_y - 40)}`. -/
theorem t2CountCol_leTE (hD : G.D = 6) {κ cH : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1.05)
    (hcH : cH ≤ 1.05) : G.t2CountCol 5 16 κ cH (epsB G 3 3.29e-4) ≤ 4.09e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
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
  have hone : ∀ B ∈ sets, ∏ b ∈ B, epsB G 3 3.29e-4 b ≤ skWKG (epsB G 3 3.29e-4) (skKey (χ B)) *
      Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
    intro B hB
    obtain ⟨hok, hBeq⟩ := hχ B hB
    have hnd : (χ B).counted.Nodup := by
      have hpw := hok.2.2.2.2.2.2
      refine hpw.imp fun {b b'} h hbb => ?_
      rw [hbb, G.blockDist_self] at h
      omega
    have hprod : ∏ b ∈ B, epsB G 3 3.29e-4 b = ((χ B).counted.map (epsB G 3 3.29e-4)).prod := by
      have h0 : ∏ b ∈ (χ B).counted.toFinset, epsB G 3 3.29e-4 b = ((χ B).counted.map (epsB G 3 3.29e-4)).prod :=
        List.prod_toFinset _ hnd
      rw [← h0, ← hBeq]
    have h := skel_trickG (χ B) hok (εf := epsB G 3 3.29e-4) epsB3_nonneg (lam := 0.03) (s := 0.015) (kb := 1.05)
      (cb := 1.05) (by norm_num) (by norm_num) hκ0 hκ hcH
    have e1 : (0.03 : ℝ) * 1.05 = 0.0315 := by norm_num
    have e2 : 2 * ((G.D : ℕ) : ℝ) * (1 + 1.05) = 24.6 := by rw [hD]; norm_num
    have e3 : (0.03 : ℝ) * (2 * ((G.D : ℕ) : ℝ) + 1.05 * ((G.D : ℕ) : ℝ) + 1.05 * ((Stage1.hs 16 : ℕ) : ℝ) +
        1.05 * (((Stage1.hs 16 : ℕ) : ℝ) + ((G.D - 1 + 16 : ℕ) : ℝ) + 1) + 1.05) = 0.03 * 61.35 := by
      rw [hD, hhs]
      norm_num
    have e4 : -0.015 * ((G.ny : ℝ) - (2 * ((Stage1.hs 16 : ℕ) : ℝ) + ((G.D - 1 + 16 : ℕ) : ℝ) + 1)) =
        -0.015 * ((G.ny : ℝ) - 40) := by
      rw [hD, hhs]
      norm_num
    rw [e1, e2, e3, e4, skWG_eq_skWKG] at h
    rw [hprod]
    exact h
  -- the sum over sets as a sum over keys
  have hinj : Set.InjOn (fun B => skKey (χ B)) (sets : Set (Finset G.Block)) := by
    intro B hB B' hB' h
    obtain ⟨-, hBeq⟩ := hχ B hB
    obtain ⟨-, hBeq'⟩ := hχ B' hB'
    simp only at h
    rw [hBeq, hBeq', counted_eq_countedK, counted_eq_countedK, h]
  have hkeys : ∀ k ∈ sets.image (fun B => skKey (χ B)), SkKeyOKE329 k := by
    intro k hk
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hk
    exact skKeyOK_ofE329 hD (χ B) (hχ B hB).1
  have hsum := sum_keys_leTE hD _ hkeys
  rw [Finset.sum_image (f := skWKG (epsB G 3 3.29e-4)) hinj] at hsum
  have hE := exp_ends_leE329
  have hT := topB_true_leTE
  have he0 : 0 ≤ Real.exp (0.03 * 61.35) := (Real.exp_pos _).le
  have hf0 : 0 ≤ Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := (Real.exp_pos _).le
  have hnx : (0 : ℝ) ≤ G.nx := Nat.cast_nonneg _
  calc ∑ B ∈ sets, ∏ b ∈ B, epsB G 3 3.29e-4 b
      ≤ ∑ B ∈ sets, skWKG (epsB G 3 3.29e-4) (skKey (χ B)) * Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) :=
        Finset.sum_le_sum hone
    _ = (∑ B ∈ sets, skWKG (epsB G 3 3.29e-4) (skKey (χ B))) * (Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B _ => by ring
    _ ≤ ((G.nx : ℝ) * (10 * 1.9052 * 322.2 + (topBTE true + 0.8225 * 322.2))) *
          (Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
        mul_le_mul_of_nonneg_right hsum (mul_nonneg he0 hf0)
    _ ≤ 4.09e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by
        have h1 : (G.nx : ℝ) * (10 * 1.9052 * 322.2 + (topBTE true + 0.8225 * 322.2)) ≤ (G.nx : ℝ) * 6478.3 := by
          refine mul_le_mul_of_nonneg_left ?_ hnx
          linarith
        have h2 : Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) ≤
            6.2997 * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := mul_le_mul_of_nonneg_right hE hf0
        have h3 : 0 ≤ (G.nx : ℝ) * (10 * 1.9052 * 322.2 + (topBTE true + 0.8225 * 322.2)) := by
          refine mul_nonneg hnx ?_
          have := mul_nonneg JFbdE329_nonneg hBQTE_nonneg
          obtain ⟨hq0, hq1, -⟩ := rq_boundsE329
          have : 0 ≤ (1 + (qUpE329 : ℝ)) / (1 - qUpE329) := div_nonneg (by linarith) (by linarith)
          unfold topBTE
          simp only [↓reduceIte]
          linarith
        calc ((G.nx : ℝ) * (10 * 1.9052 * 322.2 + (topBTE true + 0.8225 * 322.2))) *
              (Real.exp (0.03 * 61.35) * Real.exp (-0.015 * ((G.ny : ℝ) - 40)))
            ≤ ((G.nx : ℝ) * 6478.3) * (6.2997 * Real.exp (-0.015 * ((G.ny : ℝ) - 40))) :=
              mul_le_mul h1 h2 (mul_nonneg he0 hf0) (mul_nonneg hnx (by norm_num))
          _ ≤ 4.09e4 * G.nx * Real.exp (-0.015 * ((G.ny : ℝ) - 40)) := by nlinarith

end S3Geom

end QECML
