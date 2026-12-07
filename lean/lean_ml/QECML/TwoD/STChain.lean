import QECML.TwoD.STRoute
import QECML.TwoD.T2ColChain
import QECML.TwoD.T2FinalT354

/-!
# Stacked T2*: the T2 chain with per-block levels

The transfer of the stacked chain at `κ = 869/181`, `ε_b = 3.62e-4`, `λ = 0.028`: family keys through the stacked family
bound `FamBST` (a hypothesis `hFB` here) and the family rows of `STRoute` (`heads_leST`), top parts through the
any-ending route values and the top rows (`top_sum_leST`), and the transfer over the tails (`tail_transferST`,
`tail_transfer_exST`) with `r ≥ JbdT354 e^{λ off} h_B`, `r1 ≥ JFbdT354 e^{λ off} h_B` and the top factor
`topBST ex = J · ε_b QA(50, 50) + Sx`. Generated from `T2ColChain.lean`; the skeleton
weights with per-block levels and the λ-trick (`skWG`, `skel_trickG`) are those of `T2ColChain`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The counted blocks of a valid family key start with its landing root. -/
theorem KeyOKT354.blocks_cons {r0 : G.Block} {k : G.Block × List G.Block × G.Block} (h : KeyOKT354 r0 k) :
    k.2.1 = k.1 :: k.2.1.tail := by
  obtain ⟨f, rfl, -⟩ := h
  simp only [famKey, blocks_eq, List.cons_append, List.tail_cons]

/-- The weight of a family key splits into the jump, `e^{λ off}`, the landing root's level and the family weight. -/
theorem wFamKG_eqST (c : G.Block) (k : G.Block × List G.Block × G.Block) (hk : k.2.1 = k.1 :: k.2.1.tail) :
    wFamKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c k = jwT354 c k.1 * Real.exp (0.028 * 24.6) *
      (epsB G (869/181) 3.62e-4 k.1 * ((k.2.1.tail.map (epsB G (869/181) 3.62e-4)).prod *
        Real.exp (0.0294 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) := by
  unfold wFamKG
  rw [← jwt_eq_jwT354, jwt]
  conv_lhs => rw [hk, List.map_cons, List.prod_cons]
  rw [show (-0.028 * (bl1 c k.1 : ℝ) + 0.015 * ((k.1.2.val : ℝ) - (c.2.val : ℝ)) + 0.028 * 24.6 +
      0.0294 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))) =
      (-0.028 * (bl1 c k.1 : ℝ) + 0.015 * ((k.1.2.val : ℝ) - (c.2.val : ℝ))) + 0.028 * 24.6 +
      (0.0294 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- **The family step at `κ = 869/181`**: the head keys entered from `c`, each with its landing root, sum to at most
`J · e^{λ off} · h_B` (`J = JbdT354` with `(R)` on the jumps, `JFbdT354` without), by the per-block family bound and
the row sums of the column transfer. -/
theorem heads_leST (hFB : FamBST G (epsB G (869/181) 3.62e-4) (FcST G)) (ex : Bool) (c : G.Block)
    (K : Finset (G.Block × List G.Block × G.Block))
    (hK : ∀ k ∈ K, (ex = false → 12 ≤ G.blockDist c k.1) ∧ KeyOKT354 k.1 k) :
    ∑ k ∈ K, wFamKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c k ≤
      (if ex then JFbdT354 else JbdT354) * Real.exp (0.028 * 24.6) * hBST := by
  rw [Finset.sum_congr rfl fun k hk => wFamKG_eqST c k (hK k hk).2.blocks_cons]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K.image Prod.fst)
    (fun k hk => Finset.mem_image_of_mem _ hk)]
  have hfib : ∀ r0 ∈ K.image Prod.fst, ∑ k ∈ K with k.1 = r0, jwT354 c k.1 * Real.exp (0.028 * 24.6) *
      (epsB G (869/181) 3.62e-4 k.1 * ((k.2.1.tail.map (epsB G (869/181) 3.62e-4)).prod *
        Real.exp (0.0294 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) ≤
      Real.exp (0.028 * 24.6) * (jwT354 c r0 * (epsB G (869/181) 3.62e-4 r0 * FcST G r0)) := by
    intro r0 _
    have heq : ∀ k ∈ K.filter (fun k => k.1 = r0), jwT354 c k.1 * Real.exp (0.028 * 24.6) *
        (epsB G (869/181) 3.62e-4 k.1 * ((k.2.1.tail.map (epsB G (869/181) 3.62e-4)).prod *
          Real.exp (0.0294 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) =
        Real.exp (0.028 * 24.6) * jwT354 c r0 * epsB G (869/181) 3.62e-4 r0 * ((k.2.1.tail.map (epsB G (869/181) 3.62e-4)).prod *
          Real.exp (0.0294 * (bl1 r0 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (r0.2.val : ℝ)))) := by
      intro k hk
      rw [(Finset.mem_filter.1 hk).2]
      ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hc : 0 ≤ Real.exp (0.028 * 24.6) * jwT354 c r0 * epsB G (869/181) 3.62e-4 r0 :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (epsB_ST_nonneg r0)
    calc _ ≤ Real.exp (0.028 * 24.6) * jwT354 c r0 * epsB G (869/181) 3.62e-4 r0 * FcST G r0 := by
          refine mul_le_mul_of_nonneg_left (hFB r0 _ fun k hk => ?_) hc
          have h1 := (hK k (Finset.mem_filter.1 hk).1).2
          have h2 := (Finset.mem_filter.1 hk).2
          rw [h2] at h1
          exact h1
      _ = _ := by ring
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hrow : ∑ r0 ∈ K.image Prod.fst, jwT354 c r0 * (epsB G (869/181) 3.62e-4 r0 * FcST G r0) ≤
      hBST * (if ex then JFbdT354 else JbdT354) := by
    cases ex with
    | true => exact rowsum_fullST c _
    | false =>
      refine rowsum_ST c _ fun r0 hr0 => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr0
      exact (hK k hk).1 rfl
  calc Real.exp (0.028 * 24.6) * ∑ r0 ∈ K.image Prod.fst, jwT354 c r0 * (epsB G (869/181) 3.62e-4 r0 * FcST G r0)
      ≤ Real.exp (0.028 * 24.6) * (hBST * (if ex then JFbdT354 else JbdT354)) :=
        mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le
    _ = _ := by ring

/-- The top factor at `κ = 869/181`: `J · ε_b QA(50, 50) + Sx`. -/
noncomputable def topBST (ex : Bool) : ℝ :=
  (if ex then JFbdT354 else JbdT354) * hBQST + (1 + (qUpT354 : ℝ)) / (1 - qUpT354)

/-- **The top-part sum at `κ = 869/181`**: over any finite set of valid top parts entered from `c`, the weights (each counted
block at its level) sum to at most `topBST ex`. -/
theorem top_sum_leST (hD : G.D = 6) (ex : Bool) (c : G.Block) (T : Finset (G.Block × List G.Move × Bool))
    (hT : ∀ t ∈ T, TopOKT354 ex c t.1 t.2.1 t.2.2) :
    ∑ t ∈ T, wTopG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 ≤ topBST ex := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.2.2 = true)]
  unfold topBST
  refine add_le_add ?_ ?_
  · -- counted top roots: J ε_b QA(50, 50)
    set T1 := T.filter (fun t => t.2.2 = true) with hT1
    have hw : ∀ t ∈ T1, wTopG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 =
        epsB G (869/181) 3.62e-4 t.1 * jwt 0.028 0.015 c t.1 * gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) t.1 t.2.1 := by
      intro t ht
      rw [wTopG_eq, ite_eq_left (Finset.mem_filter.1 ht).2]
    rw [Finset.sum_congr rfl hw, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := T1.image Prod.fst)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    have hfib : ∀ et ∈ T1.image Prod.fst, ∑ t ∈ T1 with t.1 = et,
        epsB G (869/181) 3.62e-4 t.1 * jwt 0.028 0.015 c t.1 * gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) t.1 t.2.1 ≤
        jwT354 c et * (epsB G (869/181) 3.62e-4 et * valST G qaF et) := by
      intro et _
      have heq : ∀ t ∈ T1.filter (fun t => t.1 = et), epsB G (869/181) 3.62e-4 t.1 * jwt 0.028 0.015 c t.1 *
          gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) t.1 t.2.1 = epsB G (869/181) 3.62e-4 et * jwt 0.028 0.015 c et *
          (gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) et t.2.1 * (fun _ => (1 : ℝ)) (finalSt .A et t.2.1)) := by
        intro t ht
        rw [(Finset.mem_filter.1 ht).2]
        ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      have hinj : Set.InjOn (fun t : G.Block × List G.Move × Bool => t.2.1)
          ((T1.filter (fun t => t.1 = et) : Finset _) : Set (G.Block × List G.Move × Bool)) := by
        intro t ht t' ht' h
        have h1 := (Finset.mem_filter.1 ht).2
        have h2 := (Finset.mem_filter.1 ht').2
        have h3 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2
        have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht').1).2
        exact Prod.ext (h1.trans h2.symm) (Prod.ext h (h3.trans h4.symm))
      rw [← Finset.sum_image (f := fun r => gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) et r *
        (fun _ => (1 : ℝ)) (finalSt .A et r)) hinj]
      set R := (T1.filter (fun t => t.1 = et)).image (fun t : G.Block × List G.Move × Bool => t.2.1)
      have hR : ∀ r ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A et r ∧ r.length ≤ R.sup List.length := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
        have htT := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
        have htf := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2
        have hte := (Finset.mem_filter.1 ht).2
        have hok := hT t htT
        unfold TopOKT354 at hok
        rw [ite_eq_left htf] at hok
        refine ⟨hte ▸ hok.2, Finset.le_sup (f := List.length) hr⟩
      have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG_nonneg (epsB_ST_nonneg (G := G)) 0.0294 0.015)
        (e := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (R.sup List.length) .A et R hR
      have h2 := route_any_ST hD (R.sup List.length) .A et
      have h3 : ∑ r ∈ R, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r) ≤
          valST G qaF et := h1.trans h2
      have hc : 0 ≤ epsB G (869/181) 3.62e-4 et * jwt 0.028 0.015 c et :=
        mul_nonneg (epsB_ST_nonneg et) (jwt_nonneg _ _ _ _)
      calc epsB G (869/181) 3.62e-4 et * jwt 0.028 0.015 c et *
            ∑ r ∈ R, gwt (t2gG (epsB G (869/181) 3.62e-4) 0.0294 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r)
          ≤ epsB G (869/181) 3.62e-4 et * jwt 0.028 0.015 c et * valST G qaF et := mul_le_mul_of_nonneg_left h3 hc
        _ = _ := by
            rw [jwt_eq_jwT354]
            ring
    refine (Finset.sum_le_sum hfib).trans ?_
    have hrow : ∑ et ∈ T1.image Prod.fst, jwT354 c et * (epsB G (869/181) 3.62e-4 et * valST G qaF et) ≤
        hBQST * (if ex then JFbdT354 else JbdT354) := by
      cases ex with
      | true => exact top_row_fullST c _
      | false =>
        refine top_rowST c _ fun et het => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 het
        have hok := hT t (Finset.mem_filter.1 ht).1
        unfold TopOKT354 at hok
        rw [ite_eq_left (Finset.mem_filter.1 ht).2] at hok
        exact hok.1 rfl
    calc _ ≤ hBQST * (if ex then JFbdT354 else JbdT354) := hrow
      _ = _ := by ring
  · -- uncounted top roots in the top row: Sx
    set T2 := T.filter (fun t => ¬ t.2.2 = true) with hT2
    have hw : ∀ t ∈ T2, wTopG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 = jwt 0.028 0.015 c t.1 := by
      intro t ht
      have htf := (Finset.mem_filter.1 ht).2
      have hok := hT t (Finset.mem_filter.1 ht).1
      unfold TopOKT354 at hok
      rw [ite_eq_right htf] at hok
      rw [wTopG_eq, ite_eq_right htf, hok.1]
      simp [gwt]
    rw [Finset.sum_congr rfl hw]
    have hny : 1 ≤ G.ny := G.hny
    have hinj : Set.InjOn (fun t : G.Block × List G.Move × Bool => t.1) ((T2 : Finset _) : Set _) := by
      intro t ht t' ht' h
      have hf1 := (Finset.mem_filter.1 ht).2
      have hf2 := (Finset.mem_filter.1 ht').2
      have hok1 := hT t (Finset.mem_filter.1 ht).1
      have hok2 := hT t' (Finset.mem_filter.1 ht').1
      unfold TopOKT354 at hok1 hok2
      rw [ite_eq_right hf1] at hok1
      rw [ite_eq_right hf2] at hok2
      have e3 : t.2.2 = t'.2.2 := by
        cases h1 : t.2.2 <;> cases h2 : t'.2.2 <;> simp_all
      exact Prod.ext h (Prod.ext (hok1.1.trans hok2.1.symm) e3)
    rw [← Finset.sum_image (f := fun e => jwt 0.028 0.015 c e) hinj]
    refine row_sum_leT354 c ⟨G.ny - 1, by omega⟩ (by have := c.2.isLt; simp; omega) _ fun e he => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    have hok := hT t (Finset.mem_filter.1 ht).1
    unfold TopOKT354 at hok
    rw [ite_eq_right (Finset.mem_filter.1 ht).2] at hok
    exact Fin.ext (by simp; omega)

/-- The tails without families: their weight is the top weight. -/
theorem tails_nil_leST (hD : G.D = 6) (ex : Bool) (c : G.Block) (T : Finset (TailD G))
    (hT : ∀ t ∈ T, t.1 = [] ∧ TailOKT354 ex c t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∑ t ∈ T, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ topBST ex := by
  have hw : ∀ t ∈ T, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 =
      wTopG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 c t.2.1 t.2.2.1 t.2.2.2 := by
    intro t ht
    rw [(hT t ht).1]
    rfl
  rw [Finset.sum_congr rfl hw]
  have hinj : Set.InjOn (fun t : TailD G => t.2) ((T : Finset _) : Set (TailD G)) := by
    intro t ht t' ht' h
    exact Prod.ext ((hT t ht).1.trans (hT t' ht').1.symm) h
  rw [← Finset.sum_image (f := fun u : G.Block × List G.Move × Bool =>
    wTopG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 c u.1 u.2.1 u.2.2) hinj]
  refine top_sum_leST hD ex c _ fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  have h := (hT t ht).2
  rw [(hT t ht).1] at h
  exact h

/-- The tails with families, grouped by their first family key. -/
theorem tails_cons_leST (c : G.Block) (T : Finset (TailD G)) (hT : ∀ t ∈ T, t.1 ≠ []) (B : ℝ)
    (hrest : ∀ k, ∀ U : Finset (TailD G), (∀ u ∈ U, (k :: u.1, u.2) ∈ T) →
      ∑ u ∈ U, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 ≤ B) :
    ∑ t ∈ T, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
      (∑ k ∈ T.image (fun t => t.1.headD (c, [], c)), wFamKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c k) * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : TailD G => t.1.headD (c, [], c))
    (t := T.image (fun t => t.1.headD (c, [], c))) (fun t ht => Finset.mem_image_of_mem _ ht), Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hform : ∀ t ∈ T.filter (fun t => t.1.headD (c, [], c) = k), t = (k :: t.1.tail, t.2) := by
    intro t ht
    obtain ⟨htT, hk⟩ := Finset.mem_filter.1 ht
    obtain ⟨t1, t2⟩ := t
    cases t1 with
    | nil => exact absurd rfl (hT _ htT)
    | cons a l =>
      simp only [List.headD_cons] at hk
      subst hk
      rfl
  have hw : ∀ t ∈ T.filter (fun t => t.1.headD (c, [], c) = k),
      tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 =
      wFamKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c k *
        tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.2 t.1.tail t.2.1 t.2.2.1 t.2.2.2 := by
    intro t ht
    conv_lhs => rw [hform t ht]
    rfl
  rw [Finset.sum_congr rfl hw, ← Finset.mul_sum]
  have hinj : Set.InjOn (fun t : TailD G => ((t.1.tail, t.2) : TailD G))
      ((T.filter (fun t => t.1.headD (c, [], c) = k) : Finset _) : Set (TailD G)) := by
    intro t ht t' ht' h
    rw [hform t ht, hform t' ht']
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  rw [← Finset.sum_image (f := fun u : TailD G =>
    tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 k.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2) hinj]
  refine mul_le_mul_of_nonneg_left (hrest k _ fun u hu => ?_) (wFamKG_nonneg epsB_ST_nonneg _ _ _ _ _ _)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  rw [← hform t ht]
  exact (Finset.mem_filter.1 ht).1

/-- **The transfer at `κ = 869/181`** (all jumps with `(R)`): for every `B ≥ 0` with `topBST false + r B ≤ B`, the weights of
any finite set of valid tails entered from a cover sum to at most `B`. -/
theorem tail_transferST (hD : G.D = 6) (hFB : FamBST G (epsB G (869/181) 3.62e-4) (FcST G)) {r B : ℝ} (hr : JbdT354 * Real.exp (0.028 * 24.6) * hBST ≤ r) (hB0 : 0 ≤ B)
    (hB : topBST false + r * B ≤ B) :
    ∀ (n : ℕ) (c : G.Block) (T : Finset (TailD G)),
      (∀ t ∈ T, t.1.length ≤ n ∧ TailOKT354 false c t.1 t.2.1 t.2.2.1 t.2.2.2) →
      ∑ t ∈ T, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ B := by
  intro n
  induction n with
  | zero =>
    intro c T hT
    have h := tails_nil_leST hD false c T fun t ht => ⟨List.eq_nil_of_length_eq_zero (by have := (hT t ht).1; omega),
      (hT t ht).2⟩
    have hrB : 0 ≤ r * B := by
      have : 0 ≤ JbdT354 * Real.exp (0.028 * 24.6) * hBST :=
        mul_nonneg (mul_nonneg JbdT354_nonneg (Real.exp_pos _).le) hBST_nonneg
      exact mul_nonneg (this.trans hr) hB0
    linarith
  | succ n ih =>
    intro c T hT
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.1 = [])]
    have h0 := tails_nil_leST hD false c (T.filter (fun t => t.1 = [])) fun t ht =>
      ⟨(Finset.mem_filter.1 ht).2, (hT t (Finset.mem_filter.1 ht).1).2⟩
    have h1 := tails_cons_leST c (T.filter (fun t => ¬ t.1 = [])) (fun t ht => (Finset.mem_filter.1 ht).2) B
      (fun k U hU => ih k.2.2 U fun u hu => by
        have hmem := hU u hu
        obtain ⟨hlen, hok⟩ := hT _ (Finset.mem_filter.1 hmem).1
        simp only [List.length_cons] at hlen
        exact ⟨by omega, hok.2.2⟩)
    have hheads := heads_leST hFB false c ((T.filter (fun t => ¬ t.1 = [])).image
      (fun t => t.1.headD (c, [], c))) (fun k hk => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨htT, hne⟩ := Finset.mem_filter.1 ht
        obtain ⟨-, hok⟩ := hT t htT
        obtain ⟨t1, t2⟩ := t
        cases t1 with
        | nil => exact absurd rfl hne
        | cons a l =>
          rw [List.headD_cons]
          exact ⟨hok.1, hok.2.1⟩)
    simp only [Bool.false_eq_true, ↓reduceIte] at hheads
    have h2 := mul_le_mul_of_nonneg_right (hheads.trans hr) hB0
    linarith

/-- **The transfer at `κ = 869/181` with an exempt first jump**: `topBST true + r1 · B`. -/
theorem tail_transfer_exST (hD : G.D = 6) (hFB : FamBST G (epsB G (869/181) 3.62e-4) (FcST G)) {r B r1 : ℝ} (hr : JbdT354 * Real.exp (0.028 * 24.6) * hBST ≤ r)
    (hB0 : 0 ≤ B) (hB : topBST false + r * B ≤ B) (hr1 : JFbdT354 * Real.exp (0.028 * 24.6) * hBST ≤ r1)
    (c : G.Block) (T : Finset (TailD G)) (hT : ∀ t ∈ T, TailOKT354 true c t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∑ t ∈ T, tailWKG (epsB G (869/181) 3.62e-4) 0.028 0.0294 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ topBST true + r1 * B := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.1 = [])]
  have h0 := tails_nil_leST hD true c (T.filter (fun t => t.1 = [])) fun t ht =>
    ⟨(Finset.mem_filter.1 ht).2, hT t (Finset.mem_filter.1 ht).1⟩
  have h1 := tails_cons_leST c (T.filter (fun t => ¬ t.1 = [])) (fun t ht => (Finset.mem_filter.1 ht).2) B
    (fun k U hU => tail_transferST hD hFB hr hB0 hB (U.sup fun u => u.1.length) k.2.2 U fun u hu => by
      have hmem := hU u hu
      have hok := hT _ (Finset.mem_filter.1 hmem).1
      exact ⟨Finset.le_sup (f := fun u : TailD G => u.1.length) hu, hok.2.2⟩)
  have hheads := heads_leST hFB true c ((T.filter (fun t => ¬ t.1 = [])).image
    (fun t => t.1.headD (c, [], c))) (fun k hk => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨htT, hne⟩ := Finset.mem_filter.1 ht
      have hok := hT t htT
      obtain ⟨t1, t2⟩ := t
      cases t1 with
      | nil => exact absurd rfl hne
      | cons a l =>
        rw [List.headD_cons]
        exact ⟨hok.1, hok.2.1⟩)
  simp only [↓reduceIte] at hheads
  have h2 := mul_le_mul_of_nonneg_right (hheads.trans hr1) hB0
  linarith

end S3Geom

end QECML
