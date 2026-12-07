import QECML.TwoD.T2ColRoute

/-!
# Type-dependent levels: the T2 chain with per-block levels

The skeleton weights of `T2Trick` with every counted block at its own level `εf` (`skWG`), the λ-trick for them
(`skel_trickG`), and the transfer of `T2TransferE329` at `κ = 3`: family keys through the per-block family bound and
the row sums of `T2ColRow` (`heads_leTE`), top parts through the any-ending route values and the top row sums
(`top_sum_leTE`), and the transfer over the tails (`tail_transferTE`, `tail_transfer_exTE`) with
`r ≥ JbdE329 e^{λ off} h_B`, `r1 ≥ JFbdE329 e^{λ off} h_B` and the top factor
`topBTE ex = J · ε_b QA(30, 30) + Sx`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-! ### Skeleton weights with per-block levels -/

/-- The weight of an intermediate family entered from the cover `c`, each counted block at its level. -/
noncomputable def wFamG (εf : G.Block → ℝ) (lam mu s off : ℝ) (c : G.Block) (f : G.CRoute × G.Wit) : ℝ :=
  ((f.1.blocks ++ f.2.blocks).map εf).prod * Real.exp (Xf lam mu s off c f)

/-- The weight of the top part entered from the cover `c`, each counted block at its level. -/
noncomputable def wTopG (εf : G.Block → ℝ) (lam mu s : ℝ) (c et : G.Block) (mst : List G.Move) (tf : Bool) : ℝ :=
  (if tf then εf et else 1) * (mst.map fun m => εf m.blk).prod * Real.exp (Xt lam mu s c et mst)

/-- The weight of the part of a skeleton after a cover `c`. -/
noncomputable def tailWG (εf : G.Block → ℝ) (lam mu s off : ℝ) :
    G.Block → List (G.CRoute × G.Wit) → G.Block → List G.Move → Bool → ℝ
  | c, [], et, mst, tf => wTopG εf lam mu s c et mst tf
  | c, f :: rest, et, mst, tf => wFamG εf lam mu s off c f * tailWG εf lam mu s off f.1.last rest et mst tf

/-- The weight of a skeleton, each counted block at its level. -/
noncomputable def skWG (εf : G.Block → ℝ) (lam mu s off : ℝ) (sk : G.T2Sk) : ℝ :=
  gwt (t2gG εf mu s) sk.b0 sk.ms0 * tailWG εf lam mu s off (endBlock sk.b0 sk.ms0) sk.fams sk.et sk.mst sk.tf

/-- The counted blocks after a cover. -/
def tailBlocks (fams : List (G.CRoute × G.Wit)) (et : G.Block) (mst : List G.Move) (tf : Bool) : List G.Block :=
  fams.flatMap (fun f => f.1.blocks ++ f.2.blocks) ++ ((if tf then [et] else []) ++ mst.map Move.blk)

theorem tailWG_eq (εf : G.Block → ℝ) (lam mu s off : ℝ) (et : G.Block) (mst : List G.Move) (tf : Bool) :
    ∀ (fams : List (G.CRoute × G.Wit)) (c : G.Block),
      tailWG εf lam mu s off c fams et mst tf =
        ((tailBlocks fams et mst tf).map εf).prod * Real.exp (tailE lam mu s off c fams et mst)
  | [], c => by
    simp only [tailWG, wTopG, tailBlocks, tailE, List.flatMap_nil, List.nil_append, List.map_append,
      List.prod_append, List.map_map]
    split_ifs <;> simp [Function.comp_def]
  | f :: rest, c => by
    rw [tailWG, tailWG_eq εf lam mu s off et mst tf rest f.1.last, wFamG, tailE, Real.exp_add]
    simp only [tailBlocks, List.flatMap_cons, List.append_assoc, List.map_append, List.prod_append]
    ring

theorem counted_eq_tailBlocks (sk : G.T2Sk) :
    sk.counted = sk.ms0.map Move.blk ++ tailBlocks sk.fams sk.et sk.mst sk.tf := rfl

/-- **The λ-trick with per-block levels**: on a valid skeleton, the product of the levels of the counted blocks is at
most the per-block skeleton weight times the constant of the metric constraint and the height tilt. -/
theorem skel_trickG (sk : G.T2Sk) {D A0 A1 hs Sw : ℕ} {κ cH : ℝ} (hok : sk.OK D A0 A1 hs Sw κ cH)
    {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) {lam s kb cb : ℝ} (hlam : 0 ≤ lam) (hs0 : 0 ≤ s) (hκ0 : 0 ≤ κ)
    (hκ : κ ≤ kb) (hcH : cH ≤ cb) :
    (sk.counted.map εf).prod ≤ skWG εf lam (lam * kb) s (2 * D * (1 + kb)) sk *
      Real.exp (lam * (2 * D + kb * D + kb * hs + kb * (hs + A1 + 1) + cb)) *
      Real.exp (-s * ((G.ny : ℝ) - (2 * hs + A1 + 1))) := by
  obtain ⟨⟨hb0, -⟩, -, ⟨-, -, -, -, -, -, hend, -⟩, -, hmet, -⟩ := hok
  set σ0 := endBlock sk.b0 sk.ms0 with hσ0
  set e1 := endBlock sk.et sk.mst with he1
  have hW : skWG εf lam (lam * kb) s (2 * D * (1 + kb)) sk = (sk.counted.map εf).prod *
      Real.exp (lam * kb * (rnorm sk.b0 sk.ms0 : ℝ) + s * ((σ0.2.val : ℝ) - (sk.b0.2.val : ℝ)) +
        (-lam * (jsum σ0 sk.fams sk.et : ℝ) + lam * kb * (ssum sk.fams : ℝ) +
          lam * (2 * D * (1 + kb)) * (sk.fams.length : ℝ) + lam * kb * (rnorm sk.et sk.mst : ℝ) +
          s * ((e1.2.val : ℝ) - (σ0.2.val : ℝ)))) := by
    rw [skWG, gwt_t2gG, tailWG_eq, tailE_eq, counted_eq_tailBlocks, List.map_append, List.prod_append,
      List.map_map, ← hσ0, ← he1]
    conv_rhs => rw [Real.exp_add]
    simp only [Function.comp_def]
    ring
  rw [hW]
  have hmet' : (jsum σ0 sk.fams sk.et : ℝ) ≤ κ * (ssum sk.fams : ℝ) + 2 * D * (sk.fams.length + 1) +
      2 * D * κ * sk.fams.length + κ * ((σ0.2.val : ℝ) + D) + κ * ((G.ny : ℝ) - sk.et.2.val) + cH := hmet
  have hσr : (σ0.2.val : ℝ) ≤ (hs : ℝ) + (rnorm sk.b0 sk.ms0 : ℝ) := by
    have h1 := row_le_bdl1 sk.b0 σ0
    have h2 : (bdl1 sk.b0 σ0 : ℝ) ≤ (rnorm sk.b0 sk.ms0 : ℝ) := by exact_mod_cast bdl1_le_rnorm sk.b0 sk.ms0
    have h3 : (sk.b0.2.val : ℝ) ≤ hs := by exact_mod_cast hb0
    linarith
  have hetr : (G.ny : ℝ) - sk.et.2.val ≤ (hs : ℝ) + A1 + 1 + (rnorm sk.et sk.mst : ℝ) := by
    have h1 := row_le_bdl1 sk.et e1
    have h2 : (bdl1 sk.et e1 : ℝ) ≤ (rnorm sk.et sk.mst : ℝ) := by exact_mod_cast bdl1_le_rnorm sk.et sk.mst
    have h3 : (G.ny : ℝ) ≤ (e1.2.val : ℝ) + 1 + hs + A1 := by exact_mod_cast hend
    linarith
  have hclimb : (G.ny : ℝ) - (2 * hs + A1 + 1) ≤ (e1.2.val : ℝ) - (sk.b0.2.val : ℝ) := by
    have h3 : (G.ny : ℝ) ≤ (e1.2.val : ℝ) + 1 + hs + A1 := by exact_mod_cast hend
    have h4 : (sk.b0.2.val : ℝ) ≤ hs := by exact_mod_cast hb0
    linarith
  have hny : (sk.et.2.val : ℝ) ≤ G.ny := by exact_mod_cast sk.et.2.isLt.le
  have hss : (0 : ℝ) ≤ ssum sk.fams := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ sk.fams.length := Nat.cast_nonneg _
  have hσ0nn : (0 : ℝ) ≤ (σ0.2.val : ℝ) + D := by positivity
  have hmono : κ * (ssum sk.fams : ℝ) + 2 * D * (sk.fams.length + 1) + 2 * D * κ * sk.fams.length +
      κ * ((σ0.2.val : ℝ) + D) + κ * ((G.ny : ℝ) - sk.et.2.val) + cH ≤
      kb * (ssum sk.fams : ℝ) + 2 * D * (sk.fams.length + 1) + 2 * D * kb * sk.fams.length +
      kb * ((σ0.2.val : ℝ) + D) + kb * ((G.ny : ℝ) - sk.et.2.val) + cb := by
    have h1 := mul_le_mul_of_nonneg_right hκ hss
    have h2 := mul_le_mul_of_nonneg_right hκ hm
    have h3 := mul_le_mul_of_nonneg_right hκ hσ0nn
    have h4 := mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 hny)
    have hD0 : (0 : ℝ) ≤ 2 * D := by positivity
    have h2' := mul_le_mul_of_nonneg_left h2 hD0
    nlinarith
  have hkb : 0 ≤ kb := hκ0.trans hκ
  have key : 0 ≤ lam * kb * (rnorm sk.b0 sk.ms0 : ℝ) + s * ((σ0.2.val : ℝ) - (sk.b0.2.val : ℝ)) +
      (-lam * (jsum σ0 sk.fams sk.et : ℝ) + lam * kb * (ssum sk.fams : ℝ) +
        lam * (2 * D * (1 + kb)) * (sk.fams.length : ℝ) + lam * kb * (rnorm sk.et sk.mst : ℝ) +
        s * ((e1.2.val : ℝ) - (σ0.2.val : ℝ))) +
      lam * (2 * D + kb * D + kb * hs + kb * (hs + A1 + 1) + cb) +
      -s * ((G.ny : ℝ) - (2 * hs + A1 + 1)) := by
    have t1 : 0 ≤ lam * (kb * (ssum sk.fams : ℝ) + kb * (rnorm sk.b0 sk.ms0 : ℝ) + kb * (rnorm sk.et sk.mst : ℝ) +
        2 * D * (1 + kb) * sk.fams.length + (2 * D + kb * D + kb * hs + kb * (hs + A1 + 1) + cb) -
        (jsum σ0 sk.fams sk.et : ℝ)) := by
      refine mul_nonneg hlam ?_
      have u1 := mul_le_mul_of_nonneg_left hσr hkb
      have u2 := mul_le_mul_of_nonneg_left hetr hkb
      nlinarith
    have t2 : 0 ≤ s * ((e1.2.val : ℝ) - (sk.b0.2.val : ℝ) - ((G.ny : ℝ) - (2 * hs + A1 + 1))) :=
      mul_nonneg hs0 (by linarith)
    nlinarith
  have hpow : 0 ≤ (sk.counted.map εf).prod := prod_map_nonneg hε _
  calc (sk.counted.map εf).prod = (sk.counted.map εf).prod * 1 := (mul_one _).symm
    _ ≤ (sk.counted.map εf).prod * (Real.exp (lam * kb * (rnorm sk.b0 sk.ms0 : ℝ) +
          s * ((σ0.2.val : ℝ) - (sk.b0.2.val : ℝ)) +
          (-lam * (jsum σ0 sk.fams sk.et : ℝ) + lam * kb * (ssum sk.fams : ℝ) +
            lam * (2 * D * (1 + kb)) * (sk.fams.length : ℝ) + lam * kb * (rnorm sk.et sk.mst : ℝ) +
            s * ((e1.2.val : ℝ) - (σ0.2.val : ℝ)))) *
          Real.exp (lam * (2 * D + kb * D + kb * hs + kb * (hs + A1 + 1) + cb)) *
          Real.exp (-s * ((G.ny : ℝ) - (2 * hs + A1 + 1)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hpow
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.one_le_exp key
    _ = _ := by ring

/-! ### Keys and the family step at `κ = 3` -/

/-- The weight of a family key entered from the cover `c`, each counted block at its level. -/
noncomputable def wFamKG (εf : G.Block → ℝ) (lam mu s off : ℝ) (c : G.Block) (k : G.Block × List G.Block × G.Block) :
    ℝ :=
  (k.2.1.map εf).prod * Real.exp (-lam * (bl1 c k.1 : ℝ) + s * ((k.1.2.val : ℝ) - (c.2.val : ℝ)) + lam * off +
    mu * (bl1 k.1 k.2.2 : ℝ) + s * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ)))

theorem wFamG_eq_wFamKG (εf : G.Block → ℝ) (lam mu s off : ℝ) (c : G.Block) (f : G.CRoute × G.Wit) :
    wFamG εf lam mu s off c f = wFamKG εf lam mu s off c (famKey f) := rfl

/-- The tail weight on keys, each counted block at its level. -/
noncomputable def tailWKG (εf : G.Block → ℝ) (lam mu s off : ℝ) :
    G.Block → List (G.Block × List G.Block × G.Block) → G.Block → List G.Move → Bool → ℝ
  | c, [], et, mst, tf => wTopG εf lam mu s c et mst tf
  | c, k :: ks, et, mst, tf => wFamKG εf lam mu s off c k * tailWKG εf lam mu s off k.2.2 ks et mst tf

theorem tailWG_eq_tailWKG (εf : G.Block → ℝ) (lam mu s off : ℝ) (et : G.Block) (mst : List G.Move) (tf : Bool) :
    ∀ (fams : List (G.CRoute × G.Wit)) (c : G.Block),
      tailWG εf lam mu s off c fams et mst tf = tailWKG εf lam mu s off c (fams.map famKey) et mst tf
  | [], c => rfl
  | f :: rest, c => by
    rw [tailWG, List.map_cons, tailWKG, wFamG_eq_wFamKG, tailWG_eq_tailWKG εf lam mu s off et mst tf rest f.1.last]
    rfl

theorem wFamKG_nonneg {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) (lam mu s off : ℝ) (c : G.Block)
    (k : G.Block × List G.Block × G.Block) : 0 ≤ wFamKG εf lam mu s off c k :=
  mul_nonneg (prod_map_nonneg hε _) (Real.exp_pos _).le

/-- The counted blocks of a valid family key start with its landing root. -/
theorem KeyOKE329.blocks_cons {r0 : G.Block} {k : G.Block × List G.Block × G.Block} (h : KeyOKE329 r0 k) :
    k.2.1 = k.1 :: k.2.1.tail := by
  obtain ⟨f, rfl, -⟩ := h
  simp only [famKey, blocks_eq, List.cons_append, List.tail_cons]

/-- The weight of a family key splits into the jump, `e^{λ off}`, the landing root's level and the family weight. -/
theorem wFamKG_eqTE (c : G.Block) (k : G.Block × List G.Block × G.Block) (hk : k.2.1 = k.1 :: k.2.1.tail) :
    wFamKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c k = jwE329 c k.1 * Real.exp (0.03 * 24.6) *
      (epsB G 3 3.29e-4 k.1 * ((k.2.1.tail.map (epsB G 3 3.29e-4)).prod *
        Real.exp (0.0315 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) := by
  unfold wFamKG
  rw [← jwt_eq_jwE329, jwt]
  conv_lhs => rw [hk, List.map_cons, List.prod_cons]
  rw [show (-0.03 * (bl1 c k.1 : ℝ) + 0.015 * ((k.1.2.val : ℝ) - (c.2.val : ℝ)) + 0.03 * 24.6 +
      0.0315 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))) =
      (-0.03 * (bl1 c k.1 : ℝ) + 0.015 * ((k.1.2.val : ℝ) - (c.2.val : ℝ))) + 0.03 * 24.6 +
      (0.0315 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- **The family step at `κ = 3`**: the head keys entered from `c`, each with its landing root, sum to at most
`J · e^{λ off} · h_B` (`J = JbdE329` with `(R)` on the jumps, `JFbdE329` without), by the per-block family bound and
the row sums of the column transfer. -/
theorem heads_leTE (hD : G.D = 6) (ex : Bool) (c : G.Block) (K : Finset (G.Block × List G.Block × G.Block))
    (hK : ∀ k ∈ K, (ex = false → 12 ≤ G.blockDist c k.1) ∧ KeyOKE329 k.1 k) :
    ∑ k ∈ K, wFamKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c k ≤
      (if ex then JFbdE329 else JbdE329) * Real.exp (0.03 * 24.6) * hBTE := by
  have hFB := famBCol_TE (G := G) hD
  rw [Finset.sum_congr rfl fun k hk => wFamKG_eqTE c k (hK k hk).2.blocks_cons]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := K.image Prod.fst)
    (fun k hk => Finset.mem_image_of_mem _ hk)]
  have hfib : ∀ r0 ∈ K.image Prod.fst, ∑ k ∈ K with k.1 = r0, jwE329 c k.1 * Real.exp (0.03 * 24.6) *
      (epsB G 3 3.29e-4 k.1 * ((k.2.1.tail.map (epsB G 3 3.29e-4)).prod *
        Real.exp (0.0315 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) ≤
      Real.exp (0.03 * 24.6) * (jwE329 c r0 * (epsB G 3 3.29e-4 r0 * FcTE G r0)) := by
    intro r0 _
    have heq : ∀ k ∈ K.filter (fun k => k.1 = r0), jwE329 c k.1 * Real.exp (0.03 * 24.6) *
        (epsB G 3 3.29e-4 k.1 * ((k.2.1.tail.map (epsB G 3 3.29e-4)).prod *
          Real.exp (0.0315 * (bl1 k.1 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (k.1.2.val : ℝ))))) =
        Real.exp (0.03 * 24.6) * jwE329 c r0 * epsB G 3 3.29e-4 r0 * ((k.2.1.tail.map (epsB G 3 3.29e-4)).prod *
          Real.exp (0.0315 * (bl1 r0 k.2.2 : ℝ) + 0.015 * ((k.2.2.2.val : ℝ) - (r0.2.val : ℝ)))) := by
      intro k hk
      rw [(Finset.mem_filter.1 hk).2]
      ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hc : 0 ≤ Real.exp (0.03 * 24.6) * jwE329 c r0 * epsB G 3 3.29e-4 r0 :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (epsB3_nonneg r0)
    calc _ ≤ Real.exp (0.03 * 24.6) * jwE329 c r0 * epsB G 3 3.29e-4 r0 * FcTE G r0 := by
          refine mul_le_mul_of_nonneg_left (hFB r0 _ fun k hk => ?_) hc
          have h1 := (hK k (Finset.mem_filter.1 hk).1).2
          have h2 := (Finset.mem_filter.1 hk).2
          rw [h2] at h1
          exact h1
      _ = _ := by ring
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  have hrow : ∑ r0 ∈ K.image Prod.fst, jwE329 c r0 * (epsB G 3 3.29e-4 r0 * FcTE G r0) ≤
      hBTE * (if ex then JFbdE329 else JbdE329) := by
    cases ex with
    | true => exact rowsum_fullTE c _
    | false =>
      refine rowsum_TE c _ fun r0 hr0 => ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hr0
      exact (hK k hk).1 rfl
  calc Real.exp (0.03 * 24.6) * ∑ r0 ∈ K.image Prod.fst, jwE329 c r0 * (epsB G 3 3.29e-4 r0 * FcTE G r0)
      ≤ Real.exp (0.03 * 24.6) * (hBTE * (if ex then JFbdE329 else JbdE329)) :=
        mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le
    _ = _ := by ring

/-! ### The top part at `κ = 3` -/

theorem wTopG_eq (εf : G.Block → ℝ) (lam mu s : ℝ) (c et : G.Block) (mst : List G.Move) (tf : Bool) :
    wTopG εf lam mu s c et mst tf = (if tf then εf et else 1) * jwt lam s c et * gwt (t2gG εf mu s) et mst := by
  rw [wTopG, gwt_t2gG, Xt, jwt]
  rw [show -lam * (bl1 c et : ℝ) + s * ((et.2.val : ℝ) - (c.2.val : ℝ)) + mu * (rnorm et mst : ℝ) +
      s * (((endBlock et mst).2.val : ℝ) - (et.2.val : ℝ)) =
      (-lam * (bl1 c et : ℝ) + s * ((et.2.val : ℝ) - (c.2.val : ℝ))) +
      (mu * (rnorm et mst : ℝ) + s * (((endBlock et mst).2.val : ℝ) - (et.2.val : ℝ))) by ring, Real.exp_add]
  ring

/-- The top factor at `κ = 3`: `J · ε_b QA(30, 30) + Sx`. -/
noncomputable def topBTE (ex : Bool) : ℝ :=
  (if ex then JFbdE329 else JbdE329) * hBQTE + (1 + (qUpE329 : ℝ)) / (1 - qUpE329)

theorem hBQTE_nonneg : 0 ≤ hBQTE := hBG_nonneg _ (by norm_num)

/-- **The top-part sum at `κ = 3`**: over any finite set of valid top parts entered from `c`, the weights (each counted
block at its level) sum to at most `topBTE ex`. -/
theorem top_sum_leTE (hD : G.D = 6) (ex : Bool) (c : G.Block) (T : Finset (G.Block × List G.Move × Bool))
    (hT : ∀ t ∈ T, TopOKE329 ex c t.1 t.2.1 t.2.2) :
    ∑ t ∈ T, wTopG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 c t.1 t.2.1 t.2.2 ≤ topBTE ex := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.2.2 = true)]
  unfold topBTE
  refine add_le_add ?_ ?_
  · -- counted top roots: J ε_b QA(30, 30)
    set T1 := T.filter (fun t => t.2.2 = true) with hT1
    have hw : ∀ t ∈ T1, wTopG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 c t.1 t.2.1 t.2.2 =
        epsB G 3 3.29e-4 t.1 * jwt 0.03 0.015 c t.1 * gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) t.1 t.2.1 := by
      intro t ht
      rw [wTopG_eq, ite_eq_left (Finset.mem_filter.1 ht).2]
    rw [Finset.sum_congr rfl hw, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := T1.image Prod.fst)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    have hfib : ∀ et ∈ T1.image Prod.fst, ∑ t ∈ T1 with t.1 = et,
        epsB G 3 3.29e-4 t.1 * jwt 0.03 0.015 c t.1 * gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) t.1 t.2.1 ≤
        jwE329 c et * (epsB G 3 3.29e-4 et * valTE G tabQATE et) := by
      intro et _
      have heq : ∀ t ∈ T1.filter (fun t => t.1 = et), epsB G 3 3.29e-4 t.1 * jwt 0.03 0.015 c t.1 *
          gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) t.1 t.2.1 = epsB G 3 3.29e-4 et * jwt 0.03 0.015 c et *
          (gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) et t.2.1 * (fun _ => (1 : ℝ)) (finalSt .A et t.2.1)) := by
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
      rw [← Finset.sum_image (f := fun r => gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) et r *
        (fun _ => (1 : ℝ)) (finalSt .A et r)) hinj]
      set R := (T1.filter (fun t => t.1 = et)).image (fun t : G.Block × List G.Move × Bool => t.2.1)
      have hR : ∀ r ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A et r ∧ r.length ≤ R.sup List.length := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
        have htT := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
        have htf := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2
        have hte := (Finset.mem_filter.1 ht).2
        have hok := hT t htT
        unfold TopOKE329 at hok
        rw [ite_eq_left htf] at hok
        refine ⟨hte ▸ hok.2, Finset.le_sup (f := List.length) hr⟩
      have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2gG_nonneg (epsB3_nonneg (G := G)) 0.0315 0.015)
        (e := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (R.sup List.length) .A et R hR
      have h2 := route_any_TE hD (R.sup List.length) .A et
      have h3 : ∑ r ∈ R, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r) ≤
          valTE G tabQATE et := h1.trans h2
      have hc : 0 ≤ epsB G 3 3.29e-4 et * jwt 0.03 0.015 c et :=
        mul_nonneg (epsB3_nonneg et) (jwt_nonneg _ _ _ _)
      calc epsB G 3 3.29e-4 et * jwt 0.03 0.015 c et *
            ∑ r ∈ R, gwt (t2gG (epsB G 3 3.29e-4) 0.0315 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r)
          ≤ epsB G 3 3.29e-4 et * jwt 0.03 0.015 c et * valTE G tabQATE et := mul_le_mul_of_nonneg_left h3 hc
        _ = _ := by
            rw [jwt_eq_jwE329]
            ring
    refine (Finset.sum_le_sum hfib).trans ?_
    have hrow : ∑ et ∈ T1.image Prod.fst, jwE329 c et * (epsB G 3 3.29e-4 et * valTE G tabQATE et) ≤
        hBQTE * (if ex then JFbdE329 else JbdE329) := by
      cases ex with
      | true => exact top_row_fullTE c _
      | false =>
        refine top_rowTE c _ fun et het => ?_
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 het
        have hok := hT t (Finset.mem_filter.1 ht).1
        unfold TopOKE329 at hok
        rw [ite_eq_left (Finset.mem_filter.1 ht).2] at hok
        exact hok.1 rfl
    calc _ ≤ hBQTE * (if ex then JFbdE329 else JbdE329) := hrow
      _ = _ := by ring
  · -- uncounted top roots in the top row: Sx
    set T2 := T.filter (fun t => ¬ t.2.2 = true) with hT2
    have hw : ∀ t ∈ T2, wTopG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 c t.1 t.2.1 t.2.2 = jwt 0.03 0.015 c t.1 := by
      intro t ht
      have htf := (Finset.mem_filter.1 ht).2
      have hok := hT t (Finset.mem_filter.1 ht).1
      unfold TopOKE329 at hok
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
      unfold TopOKE329 at hok1 hok2
      rw [ite_eq_right hf1] at hok1
      rw [ite_eq_right hf2] at hok2
      have e3 : t.2.2 = t'.2.2 := by
        cases h1 : t.2.2 <;> cases h2 : t'.2.2 <;> simp_all
      exact Prod.ext h (Prod.ext (hok1.1.trans hok2.1.symm) e3)
    rw [← Finset.sum_image (f := fun e => jwt 0.03 0.015 c e) hinj]
    refine row_sum_leE329 c ⟨G.ny - 1, by omega⟩ (by have := c.2.isLt; simp; omega) _ fun e he => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    have hok := hT t (Finset.mem_filter.1 ht).1
    unfold TopOKE329 at hok
    rw [ite_eq_right (Finset.mem_filter.1 ht).2] at hok
    exact Fin.ext (by simp; omega)

/-! ### The transfer over the tails at `κ = 3` -/

/-- The tails without families: their weight is the top weight. -/
theorem tails_nil_leTE (hD : G.D = 6) (ex : Bool) (c : G.Block) (T : Finset (TailD G))
    (hT : ∀ t ∈ T, t.1 = [] ∧ TailOKE329 ex c t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∑ t ∈ T, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ topBTE ex := by
  have hw : ∀ t ∈ T, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 =
      wTopG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 c t.2.1 t.2.2.1 t.2.2.2 := by
    intro t ht
    rw [(hT t ht).1]
    rfl
  rw [Finset.sum_congr rfl hw]
  have hinj : Set.InjOn (fun t : TailD G => t.2) ((T : Finset _) : Set (TailD G)) := by
    intro t ht t' ht' h
    exact Prod.ext ((hT t ht).1.trans (hT t' ht').1.symm) h
  rw [← Finset.sum_image (f := fun u : G.Block × List G.Move × Bool =>
    wTopG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 c u.1 u.2.1 u.2.2) hinj]
  refine top_sum_leTE hD ex c _ fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  have h := (hT t ht).2
  rw [(hT t ht).1] at h
  exact h

/-- The tails with families, grouped by their first family key. -/
theorem tails_cons_leTE (c : G.Block) (T : Finset (TailD G)) (hT : ∀ t ∈ T, t.1 ≠ []) (B : ℝ)
    (hrest : ∀ k, ∀ U : Finset (TailD G), (∀ u ∈ U, (k :: u.1, u.2) ∈ T) →
      ∑ u ∈ U, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2 ≤ B) :
    ∑ t ∈ T, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤
      (∑ k ∈ T.image (fun t => t.1.headD (c, [], c)), wFamKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c k) * B := by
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
      tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 =
      wFamKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c k *
        tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.2 t.1.tail t.2.1 t.2.2.1 t.2.2.2 := by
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
    tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 k.2.2 u.1 u.2.1 u.2.2.1 u.2.2.2) hinj]
  refine mul_le_mul_of_nonneg_left (hrest k _ fun u hu => ?_) (wFamKG_nonneg epsB3_nonneg _ _ _ _ _ _)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
  rw [← hform t ht]
  exact (Finset.mem_filter.1 ht).1

/-- **The transfer at `κ = 3`** (all jumps with `(R)`): for every `B ≥ 0` with `topBTE false + r B ≤ B`, the weights of
any finite set of valid tails entered from a cover sum to at most `B`. -/
theorem tail_transferTE (hD : G.D = 6) {r B : ℝ} (hr : JbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ r) (hB0 : 0 ≤ B)
    (hB : topBTE false + r * B ≤ B) :
    ∀ (n : ℕ) (c : G.Block) (T : Finset (TailD G)),
      (∀ t ∈ T, t.1.length ≤ n ∧ TailOKE329 false c t.1 t.2.1 t.2.2.1 t.2.2.2) →
      ∑ t ∈ T, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ B := by
  intro n
  induction n with
  | zero =>
    intro c T hT
    have h := tails_nil_leTE hD false c T fun t ht => ⟨List.eq_nil_of_length_eq_zero (by have := (hT t ht).1; omega),
      (hT t ht).2⟩
    have hrB : 0 ≤ r * B := by
      have : 0 ≤ JbdE329 * Real.exp (0.03 * 24.6) * hBTE :=
        mul_nonneg (mul_nonneg JbdE329_nonneg (Real.exp_pos _).le) hBTE_nonneg
      exact mul_nonneg (this.trans hr) hB0
    linarith
  | succ n ih =>
    intro c T hT
    rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.1 = [])]
    have h0 := tails_nil_leTE hD false c (T.filter (fun t => t.1 = [])) fun t ht =>
      ⟨(Finset.mem_filter.1 ht).2, (hT t (Finset.mem_filter.1 ht).1).2⟩
    have h1 := tails_cons_leTE c (T.filter (fun t => ¬ t.1 = [])) (fun t ht => (Finset.mem_filter.1 ht).2) B
      (fun k U hU => ih k.2.2 U fun u hu => by
        have hmem := hU u hu
        obtain ⟨hlen, hok⟩ := hT _ (Finset.mem_filter.1 hmem).1
        simp only [List.length_cons] at hlen
        exact ⟨by omega, hok.2.2⟩)
    have hheads := heads_leTE hD false c ((T.filter (fun t => ¬ t.1 = [])).image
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

/-- **The transfer at `κ = 3` with an exempt first jump**: `topBTE true + r1 · B`. -/
theorem tail_transfer_exTE (hD : G.D = 6) {r B r1 : ℝ} (hr : JbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ r)
    (hB0 : 0 ≤ B) (hB : topBTE false + r * B ≤ B) (hr1 : JFbdE329 * Real.exp (0.03 * 24.6) * hBTE ≤ r1)
    (c : G.Block) (T : Finset (TailD G)) (hT : ∀ t ∈ T, TailOKE329 true c t.1 t.2.1 t.2.2.1 t.2.2.2) :
    ∑ t ∈ T, tailWKG (epsB G 3 3.29e-4) 0.03 0.0315 0.015 24.6 c t.1 t.2.1 t.2.2.1 t.2.2.2 ≤ topBTE true + r1 * B := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.1 = [])]
  have h0 := tails_nil_leTE hD true c (T.filter (fun t => t.1 = [])) fun t ht =>
    ⟨(Finset.mem_filter.1 ht).2, hT t (Finset.mem_filter.1 ht).1⟩
  have h1 := tails_cons_leTE c (T.filter (fun t => ¬ t.1 = [])) (fun t ht => (Finset.mem_filter.1 ht).2) B
    (fun k U hU => tail_transferTE hD hr hB0 hB (U.sup fun u => u.1.length) k.2.2 U fun u hu => by
      have hmem := hU u hu
      have hok := hT _ (Finset.mem_filter.1 hmem).1
      exact ⟨Finset.le_sup (f := fun u : TailD G => u.1.length) hu, hok.2.2⟩)
  have hheads := heads_leTE hD true c ((T.filter (fun t => ¬ t.1 = [])).image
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
