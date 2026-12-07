import QECML.TwoD.T2ColTabT1
import QECML.TwoD.T2ColRoute
import QECML.TwoD.RouteNumE329

/-!
# Type-dependent levels: the T1 count at `κ = 3`

The T1 count with every counted block at its own level (`routeCountCol`: `Π_{b ∈ B} εf(b)` in place of `ε^{|B|}`),
at `(D, a0, a1) = (6, 5, 16)`, edge columns at `3 ε_b`, `ε_b = 3.29e-4`, tilt `s = 0.1`:

* `t1gG`, `gwt_t1gG`: the T1 move weights per block (`εf(b) e^{s Δy}`).
* `route_t1_TE`: T1 route words weigh at most the values `V1A`, `V1B`, `V1C` of the class of the start column.
* `routeCountCol_leTE`: `routeCountCol ≤ 10 · 3.917 · n_x e^{-0.1 (n_y - 40)} ≤ 40 n_x e^{-0.1 (n_y - 40)}`.
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- **The T1 move weights per block**: `εf(b) e^{s (row of the next block - row of cur)}`. -/
noncomputable def t1gG (εf : G.Block → ℝ) (s : ℝ) (cur : G.Block) (m : G.Move) : ℝ :=
  εf m.blk * Real.exp (s * (((nextBlk cur m).2.val : ℝ) - (cur.2.val : ℝ)))

theorem t1gG_nonneg {εf : G.Block → ℝ} (hε : ∀ b, 0 ≤ εf b) (s : ℝ) (cur : G.Block) (m : G.Move) :
    0 ≤ t1gG εf s cur m := mul_nonneg (hε _) (Real.exp_pos _).le

theorem gwt_t1gG (εf : G.Block → ℝ) (s : ℝ) : ∀ (cur : G.Block) (ms : List G.Move),
    gwt (t1gG εf s) cur ms = (ms.map fun m => εf m.blk).prod *
      Real.exp (s * (((endBlock cur ms).2.val : ℝ) - (cur.2.val : ℝ)))
  | cur, [] => by simp [gwt, endBlock]
  | cur, m :: ms => by
    rw [gwt, gwt_t1gG εf s (nextBlk cur m) ms, endBlock_cons, List.map_cons, List.prod_cons, t1gG]
    rw [show s * (((endBlock (nextBlk cur m) ms).2.val : ℝ) - (cur.2.val : ℝ)) =
        s * (((nextBlk cur m).2.val : ℝ) - (cur.2.val : ℝ)) +
          s * (((endBlock (nextBlk cur m) ms).2.val : ℝ) - ((nextBlk cur m).2.val : ℝ)) by ring, Real.exp_add]
    ring

theorem ebd_nonneg (v : ℤ × ℤ) : (0 : ℝ) ≤ ((EbdK2 v.2 : ℚ) : ℝ) :=
  Rat.cast_nonneg.2 (by
    unfold EbdK2
    split_ifs
    · exact pow_nonneg (by norm_num [rUpK2]) _
    · exact pow_nonneg (by norm_num [rInvK2]) _)

/-- **Row-tilted column reduction**: for weights `g b ≤ εf(b) · EbdK2(b_y - cur_y)`,
`Σ_{6 ≤ |b - cur|∞ ≤ A} g b · v(class b)` is at most the kernel's sum at the check class of `cur`, `· 10⁻¹⁸`. -/
theorem colred_E {A : ℕ} (hA : A ≤ 21) (cfE : ℕ)
    (hcf : ∀ j : ℕ, j < 2 * A + 1 → ∑ v ∈ (offBox 6 A).filter (fun v => v.1 = (j : ℤ) - A), EbdK2 v.2 ≤
      (lkTE cfE j : ℚ) / 1000000000000)
    (cur : G.Block) (g : G.Block → ℝ)
    (hg : ∀ b, g b ≤ epsB G 3 3.29e-4 b * ((EbdK2 (disp cur b).2 : ℚ) : ℝ)) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ A), g b * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE A cfE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) (2 * A + 1) : ℝ) /
      (1000000000000 * 1000000) := by
  have h := sum_offsets_col (G := G) 6 A (fun v => ((EbdK2 v.2 : ℚ) : ℝ)) ebd_nonneg
    (fun z => epsC G.nx 3 3.29e-4 z * (v (clsTE G.nx z.toNat) : ℝ))
    (fun z => mul_nonneg (epsC_nonneg (by norm_num) (by norm_num) z) (Nat.cast_nonneg _)) cur
  have hb := bridgeTE hA cfE (c := colSum 6 A (fun v => ((EbdK2 v.2 : ℚ) : ℝ)))
    (Qc := 1000000000000) (by norm_num) (fun j hj => by
      have hcast := Rat.cast_le (K := ℝ).2 (hcf j hj)
      push_cast at hcast
      unfold colSum
      exact hcast) v cur.1.isLt
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (h.trans hb)
  have hv : (0 : ℝ) ≤ (v (clsTE G.nx b.1.val) : ℝ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right (hg b) hv
  simp only [Int.toNat_natCast]
  calc g b * (v (clsTE G.nx b.1.val) : ℝ)
      ≤ epsB G 3 3.29e-4 b * ((EbdK2 (disp cur b).2 : ℚ) : ℝ) * (v (clsTE G.nx b.1.val) : ℝ) := this
    _ = _ := by
        unfold epsB
        ring

theorem t1gG_step_le (cur b : G.Block) :
    t1gG (epsB G 3 3.29e-4) 0.1 cur (.step b) ≤ epsB G 3 3.29e-4 b * ((EbdK2 (disp cur b).2 : ℚ) : ℝ) := by
  unfold t1gG
  refine mul_le_mul_of_nonneg_left ?_ (epsB3_nonneg b)
  have h := exp_mul_int_leK2 ((b.2.val : ℤ) - cur.2.val)
  simp only [nextBlk, disp]
  push_cast at h ⊢
  exact h

theorem t1gG_link_le (cur b : G.Block) :
    t1gG (epsB G 3 3.29e-4) 0.1 cur (.link b) ≤ epsB G 3 3.29e-4 b * ((EbdK2 (disp cur b).2 : ℚ) : ℝ) := by
  unfold t1gG
  refine mul_le_mul_of_nonneg_left ?_ (epsB3_nonneg b)
  have h := exp_mul_int_leK2 ((b.2.val : ℤ) - cur.2.val)
  simp only [nextBlk, disp]
  push_cast at h ⊢
  exact h

theorem red_E0 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      t1gG (epsB G 3 3.29e-4) 0.1 cur (.step b) * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 10 cfE0TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 21 : ℝ) / (1000000000000 * 1000000) :=
  colred_E (A := 10) (by norm_num) cfE0TE cfE0_TE cur _ (t1gG_step_le cur) v

theorem red_E1 (cur : G.Block) (v : ℕ → ℕ) :
    ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      t1gG (epsB G 3 3.29e-4) 0.1 cur (.link b) * (v (clsTE G.nx b.1.val) : ℝ) ≤
    (sumLpTE 21 cfE1TE v (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51) 43 : ℝ) / (1000000000000 * 1000000) :=
  colred_E (A := 21) (by norm_num) cfE1TE cfE1_TE cur _ (t1gG_link_le cur) v

/-- The T1 route tables by route state. -/
def tabV1GTE : GState → ℕ
  | .A => tabV1ATE
  | .B => tabV1BTE
  | .C => tabV1CTE

/-- **T1 route words at `κ = 3`**: route words with any ending under the T1 weights, each move at the level of its
block, sum to at most the T1 value of the class of the start column. -/
theorem route_t1_TE (hD : G.D = 6) (N : ℕ) (X : GState) (cur : G.Block) :
    GWsumE G.D (G.D - 1 + 5) (G.D - 1 + 16) (t1gG (epsB G 3 3.29e-4) 0.1) (fun _ => 1) N X cur ≤
      valTE G (tabV1GTE X) cur := by
  refine GWsumE_le_blk (t1gG_nonneg epsB3_nonneg _) (fun X b => valTE G (tabV1GTE X) b)
    (fun X b => valTE_nonneg _ _) (fun X cur => ?_) N X cur
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, hD]
  obtain ⟨ha, hb⟩ := ck_lt cur
  cases X with
  | A =>
    rw [gst_split_A]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t1gG (epsB G 3 3.29e-4) 0.1 cur (.step b) * valTE G tabV1ATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t1gG (epsB G 3 3.29e-4) 0.1 cur (.link b) * valTE G tabV1BTE b) ≤ valTE G tabV1ATE cur
    rw [sum_valTE, sum_valTE, valTE_cur]
    have h1 := red_E0 cur (lkTE tabV1ATE)
    have h2 := red_E1 cur (lkTE tabV1BTE)
    have hc := nat_le_real (chk1ATE _ ha _ hb)
    push_cast at hc
    linarith
  | B =>
    rw [gst_split_B]
    have hleaf : ∀ b : G.Block, t1gG (epsB G 3 3.29e-4) 0.1 cur (.leaf b) = epsB G 3 3.29e-4 b := by
      intro b
      simp [t1gG, nextBlk, Move.blk]
    show (1 : ℝ) + (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t1gG (epsB G 3 3.29e-4) 0.1 cur (.step b) * valTE G tabV1ATE b +
      ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        t1gG (epsB G 3 3.29e-4) 0.1 cur (.leaf b) * valTE G tabV1CTE cur) ≤ valTE G tabV1BTE cur
    simp only [hleaf]
    rw [sum_valTE, ← Finset.sum_mul, valTE_cur, valTE_cur]
    have h1 := red_E0 cur (lkTE tabV1ATE)
    have h2 := red_L0 cur
    have hc := nat_le_real (chk1BTE _ ha _ hb)
    push_cast at hc
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (lkTE tabV1CTE
      (nixTE (min cur.1.val 51) (min (G.nx - 1 - cur.1.val) 51))) : (0 : ℝ) ≤ _)
    nlinarith
  | C =>
    rw [gst_split_C]
    show (1 : ℝ) + ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        t1gG (epsB G 3 3.29e-4) 0.1 cur (.link b) * valTE G tabV1BTE b ≤ valTE G tabV1CTE cur
    rw [sum_valTE, valTE_cur]
    have h2 := red_E1 cur (lkTE tabV1BTE)
    have hc := nat_le_real (chk1CTE _ ha _ hb)
    push_cast at hc
    linarith

theorem valTE_V1A_le (b : G.Block) : valTE G tabV1ATE b ≤ 3.917 := by
  have hi : clsTE G.nx b.1.val < 961 := by
    unfold clsTE nixTE
    omega
  have h := nat_le_real (v1Max_TE _ hi)
  unfold valTE
  rw [div_le_iff₀ (by norm_num)]
  norm_num at h ⊢
  linarith

/-! ### The T1 count -/

/-- **The T1 count with per-block levels**: the counted-block sets of valid routes, each weighted by the product of
the levels of its blocks. -/
noncomputable def routeCountCol (G : S3Geom) (a0 a1 : ℕ) (εf : G.Block → ℝ) : ℝ :=
  ∑ B ∈ G.routeSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (Stage1.hs a1), ∏ b ∈ B, εf b

/-- **The T1 count at `κ = 3`** (`(D, a0, a1) = (6, 5, 16)`, tilt `0.1`): at most
`10 · 3.917 · n_x e^{-0.1 (n_y - 40)}`. -/
theorem routeCountCol_leTE (hD : G.D = 6) :
    G.routeCountCol 5 16 (epsB G 3 3.29e-4) ≤ (G.nx : ℝ) * 10 * 3.917 * Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
  have hhs : Stage1.hs 16 = 9 := by norm_num [Stage1.hs]
  have hH0 : ((2 * Stage1.hs 16 + (G.D - 1 + 16) + 1 : ℕ) : ℝ) = 40 := by
    rw [hD, hhs]
    norm_num
  -- a chosen route for each counted-block set
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Finset G.Block → G.Block × List G.Move,
      ∀ B ∈ G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16),
        G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) (ρ B).1 (ρ B).2 ∧
          B = ((ρ B).2.map Move.blk).toFinset := by
    refine ⟨fun B => if h : ∃ b0 ms, G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) b0 ms ∧
        B = (ms.map Move.blk).toFinset then (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else ((⟨0, G.hnx⟩, ⟨0, G.hny⟩), []), fun B hB => ?_⟩
    have h : ∃ b0 ms, G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) b0 ms ∧
        B = (ms.map Move.blk).toFinset := (Finset.mem_filter.1 hB).2
    simp only [dite_eq_left h]
    exact Classical.choose_spec (Classical.choose_spec h)
  have hnodup : ∀ b0 ms, G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) b0 ms →
      (ms.map Move.blk).Nodup := fun b0 ms hv =>
    List.Pairwise.imp (fun {b b'} h hbb => by rw [hbb, G.blockDist_self] at h; omega) hv.2.2.2.2.2.1
  have hinj : Set.InjOn ρ ((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) :
      Finset (Finset G.Block)) : Set (Finset G.Block)) := fun B hB B' hB' h => by
    rw [(hρ B hB).2, (hρ B' hB').2, h]
  -- the climb
  have hclimb : ∀ b0 ms, G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) b0 ms →
      (ms.map fun m => epsB G 3 3.29e-4 m.blk).prod ≤ gwt (t1gG (epsB G 3 3.29e-4) 0.1) b0 ms *
        Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
    intro b0 ms hv
    have hb0 : (b0.2.val : ℝ) ≤ (Stage1.hs 16 : ℝ) := by exact_mod_cast hv.1
    have htop : (G.ny : ℝ) ≤ ((endBlock b0 ms).2.val : ℝ) + 1 + (Stage1.hs 16 : ℝ) + ((G.D - 1 + 16 : ℕ) : ℝ) := by
      exact_mod_cast hv.2.2.2.2.2.2
    have hrow : (G.ny : ℝ) - 40 ≤ ((endBlock b0 ms).2.val : ℝ) - (b0.2.val : ℝ) := by
      rw [← hH0]
      push_cast at htop ⊢
      linarith
    rw [gwt_t1gG, mul_assoc, ← Real.exp_add]
    have h0 : 0 ≤ 0.1 * (((endBlock b0 ms).2.val : ℝ) - (b0.2.val : ℝ)) + -0.1 * ((G.ny : ℝ) - 40) := by
      nlinarith
    calc (ms.map fun m => epsB G 3 3.29e-4 m.blk).prod = (ms.map fun m => epsB G 3 3.29e-4 m.blk).prod * 1 :=
          (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp h0) (prod_map_nonneg (fun _ => epsB3_nonneg _) _)
  have hgram : ∀ b0 ms, G.ValidRoute G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16) b0 ms →
      GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A b0 ms := fun b0 ms hv =>
    gram_of_moves ms .A b0 hv.2.1 hv.2.2.1 hv.2.2.2.1
  have hE0 : 0 ≤ Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := (Real.exp_pos _).le
  have hfib : ∀ b0, ∑ r ∈ ((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ).filter
      (fun r => r.1 = b0), gwt (t1gG (epsB G 3 3.29e-4) 0.1) r.1 r.2 ≤ 3.917 := by
    intro b0
    have hinj2 : Set.InjOn Prod.snd ((((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image
        ρ).filter (fun r => r.1 = b0) : Finset (G.Block × List G.Move)) : Set (G.Block × List G.Move)) :=
      fun r hr r' hr' h => by
        have h1 := (Finset.mem_filter.1 hr).2
        have h2 := (Finset.mem_filter.1 hr').2
        exact Prod.ext (h1.trans h2.symm) h
    set R := (((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ).filter
      (fun r => r.1 = b0)).image Prod.snd with hR
    have hRg : ∀ ms ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A b0 ms ∧ ms.length ≤ R.sup List.length := by
      intro ms hms
      refine ⟨?_, Finset.le_sup (f := List.length) hms⟩
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hms
      obtain ⟨hrR, hr1⟩ := Finset.mem_filter.1 hr
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hrR
      have hv := (hρ B hB).1
      rw [hr1] at hv
      exact hgram _ _ hv
    have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t1gG_nonneg (epsB3_nonneg (G := G)) 0.1)
      (e := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (R.sup List.length) .A b0 R hRg
    have h2 := route_t1_TE hD (R.sup List.length) .A b0
    simp only [mul_one] at h1
    calc ∑ r ∈ ((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ).filter
          (fun r => r.1 = b0), gwt (t1gG (epsB G 3 3.29e-4) 0.1) r.1 r.2
        = ∑ r ∈ ((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ).filter
            (fun r => r.1 = b0), gwt (t1gG (epsB G 3 3.29e-4) 0.1) b0 r.2 := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [(Finset.mem_filter.1 hr).2]
      _ = ∑ ms ∈ R, gwt (t1gG (epsB G 3 3.29e-4) 0.1) b0 ms := (Finset.sum_image hinj2).symm
      _ ≤ valTE G tabV1ATE b0 := h1.trans h2
      _ ≤ 3.917 := valTE_V1A_le b0
  calc G.routeCountCol 5 16 (epsB G 3 3.29e-4)
      = ∑ B ∈ G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16), ∏ b ∈ B, epsB G 3 3.29e-4 b := rfl
    _ = ∑ B ∈ G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16),
          ((ρ B).2.map fun m => epsB G 3 3.29e-4 m.blk).prod := by
        refine Finset.sum_congr rfl fun B hB => ?_
        obtain ⟨hv, hBe⟩ := hρ B hB
        conv_lhs => rw [hBe]
        rw [List.prod_toFinset _ (hnodup _ _ hv), List.map_map]
        rfl
    _ = ∑ r ∈ (G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ,
          (r.2.map fun m => epsB G 3 3.29e-4 m.blk).prod :=
        by rw [Finset.sum_image hinj]
    _ ≤ ∑ r ∈ (G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ,
          gwt (t1gG (epsB G 3 3.29e-4) 0.1) r.1 r.2 * Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hr
        exact hclimb _ _ (hρ B hB).1
    _ = (∑ b0 ∈ univ.filter (fun b : G.Block => b.2.val ≤ Stage1.hs 16),
          ∑ r ∈ ((G.routeSets G.D (G.D - 1 + 5) (G.D - 1 + 16) (Stage1.hs 16)).image ρ).filter
            (fun r => r.1 = b0), gwt (t1gG (epsB G 3 3.29e-4) 0.1) r.1 r.2) *
          Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
        rw [← Finset.sum_mul, Finset.sum_fiberwise_of_maps_to]
        intro r hr
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hr
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hρ B hB).1.1⟩
    _ ≤ (∑ _b0 ∈ univ.filter (fun b : G.Block => b.2.val ≤ Stage1.hs 16), (3.917 : ℝ)) *
          Real.exp (-0.1 * ((G.ny : ℝ) - 40)) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun b0 _ => hfib b0) hE0
    _ = ((univ.filter (fun b : G.Block => b.2.val ≤ Stage1.hs 16)).card : ℝ) * 3.917 *
          Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G.nx : ℝ) * ((Stage1.hs 16 : ℝ) + 1) * 3.917 * Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by norm_num)) hE0
        have := card_strip_le (G := G) (Stage1.hs 16)
        exact_mod_cast this
    _ = (G.nx : ℝ) * 10 * 3.917 * Real.exp (-0.1 * ((G.ny : ℝ) - 40)) := by
        rw [show (Stage1.hs 16 : ℝ) = 9 by rw [hhs]; norm_num]
        ring

end S3Geom

end QECML
