import QECML.TwoD.T2ColFinal
import QECML.TwoD.T2ColT1
import QECML.TwoD.HeadlineT354Q

/-!
# Type-dependent levels: the 2D lemma, Theorem B and the threshold with edge columns at `3 ε_b`

Hypothesis (H) with a level per block (`HypHCol`: `P(all of T bad) ≤ Π_{c ∈ T} εf(c)`) follows from per-block bounds
by the independence of separated blocks (`hypHCol_of_block_bound`), and bounds the T1 and T2 events by the T1 and T2
counts with per-block levels. With the edge columns of each side (`x < 3`, `x ≥ n - 3`) at `κ_e ε_b` and the bulk at
`ε_b`:

* `S3Fam.H2DCol`: the 2D lemma with per-block levels; `h2dCol_TE`: it holds at `κ_e = 3`, `ε_b = 3.29e-4` with the
  constants `constsTE = (C1, s1, C2, s2, H0, nyMin) = (40, 0.1, 4.09·10⁴, 0.015, 40, 41)` for every family with `D = 6`,
  `L ≥ 2` and solver weights as in `h2d_T354`.
* `S3Fam.HstatKCol K q κ_e ε_b`: the bulk reference block has bad probability at most `ε_b`, the edge reference blocks
  at most `κ_e ε_b`.
* `theoremB_q104_TE`, `threshold_q104_TE`: for the stage-1 program with V6, `Hcov`, `D = 6`, `L ≥ 2` and
  `HstatKCol 2 0.104 3 3.29e-4`, for every `q ≤ 0.104`, `W ≥ 1`, `H ≥ 41 L`:
  `P_ML,q(fail; W, H) ≤ 40 n_x e^{-0.1 (n_y - 40)} + 4.09·10⁴ n_x e^{-0.015 (n_y - 40)}`, `n_x = max(6, ⌈W/L⌉)`,
  `n_y = ⌊H/L⌋`; and the threshold along square codes.
-/

open Filter Topology Finset Classical

namespace QECML

namespace Stage1

variable {G : S3Geom} (S : Stage1 G)

/-- **Hypothesis (H) with per-block levels**: for every set `T` of blocks in the sampled rows at pairwise block
distance at least `D`, `P(all of T bad) ≤ Π_{c ∈ T} εf(c)`. -/
def HypHCol (q : ℝ) (εf : G.Block → ℝ) : Prop :=
  ∀ T : Finset G.Block, (∀ c ∈ T, G.sampledRow c) →
    (∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → G.D ≤ G.blockDist c c') →
      prob (bernProd q) (fun E => ∀ c ∈ T, S.bad E c) ≤ ∏ c ∈ T, εf c

/-- Per-block bounds on the sampled rows give Hypothesis (H) with per-block levels (independence at block distance
`≥ D`). -/
theorem hypHCol_of_block_bound {q : ℝ} {εf : G.Block → ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hblock : ∀ c, G.sampledRow c → prob (bernProd q) (fun E => S.bad E c) ≤ εf c) : S.HypHCol q εf := by
  intro T hrow hsep
  rw [prob_forall_eq_prod q T (fun c e => G.Nbhd c e)
    (fun c hc c' hc' hne e h1 h2 => G.nbhd_disjoint (hsep c hc c' hc' hne) h1 h2)
    (fun c E => S.bad E c) (fun c _ E E' hEE => bad_local hEE)]
  exact Finset.prod_le_prod₀ (fun c _ => prob_nonneg (bernProd_nonneg hq0 hq1) _) (fun c hc => hblock c (hrow c hc))

/-- On one code: routes and Hypothesis (H) with per-block levels bound `P(T1)` by the T1 count with per-block
levels. -/
theorem prob_T1_le_routeCountCol (a0 a1 : ℕ) {q : ℝ} {εf : G.Block → ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hKs : G.Kc ≤ hs a1) (hex : S.T1RouteExistsOn a0 a1) (hH : S.HypHCol q εf) :
    prob (bernProd q) (fun E => S.T1 a0 a1 E) ≤ G.routeCountCol a0 a1 εf := by
  have hP := bernProd_nonneg (ι := G.Ed) hq0 hq1
  calc prob (bernProd q) (fun E => S.T1 a0 a1 E)
      ≤ prob (bernProd q) (fun E => ∃ B ∈ G.routeSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (hs a1),
          ∀ c ∈ B, S.bad E c) := by
        refine prob_mono hP fun E hT => ?_
        obtain ⟨b0, ms, hval, hbad⟩ := hex E hT
        refine ⟨(ms.map S3Geom.Move.blk).toFinset, ?_, fun c hc => ?_⟩
        · simp only [S3Geom.routeSets, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨b0, ms, hval, rfl⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
          exact hbad m hm
    _ ≤ ∑ B ∈ G.routeSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (hs a1),
          prob (bernProd q) (fun E => ∀ c ∈ B, S.bad E c) := prob_exists_le hP _ _
    _ ≤ G.routeCountCol a0 a1 εf := by
        refine Finset.sum_le_sum fun B hB => hH B ?_ ?_
        · simp only [S3Geom.routeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          obtain ⟨b0, ms, hval, rfl⟩ := hB
          intro c hc
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
          have hrow := hval.2.2.2.2.1 m hm
          have hhs : 1 ≤ hs a1 := by simp [hs]
          exact ⟨by omega, by omega⟩
        · simp only [S3Geom.routeSets, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          obtain ⟨b0, ms, hval, rfl⟩ := hB
          intro c hc c' hc' hne
          exact pairwise_sym_mem (fun x y h => by rw [G.blockDist_comm]; exact h) hval.2.2.2.2.2.1
            (List.mem_toFinset.1 hc) (List.mem_toFinset.1 hc') hne

/-- On one code: skeletons and Hypothesis (H) with per-block levels bound `P(T2ev ∧ ¬T1)` by the T2 count with
per-block levels. -/
theorem prob_T2ev_le_t2CountCol (a0 a1 : ℕ) (Z : Solver G) (κ cH : ℝ) {q : ℝ} {εf : G.Block → ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hex : S.T2SkelExistsOn a0 a1 Z κ cH) (hH : S.HypHCol q εf) :
    prob (bernProd q) (fun E => S.T2ev a0 a1 Z E ∧ ¬ S.T1 a0 a1 E) ≤ G.t2CountCol a0 a1 κ cH εf := by
  have hP := bernProd_nonneg (ι := G.Ed) hq0 hq1
  calc prob (bernProd q) (fun E => S.T2ev a0 a1 Z E ∧ ¬ S.T1 a0 a1 E)
      ≤ prob (bernProd q) (fun E => ∃ B ∈ G.t2SkelSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (hs a1)
          (a1 + 2 - G.D) κ cH, ∀ c ∈ B, S.bad E c) := by
        refine prob_mono hP fun E hT => ?_
        obtain ⟨sk, hok, hbad⟩ := hex E hT.1 hT.2
        refine ⟨sk.counted.toFinset, ?_, fun c hc => hbad c (List.mem_toFinset.1 hc)⟩
        simp only [S3Geom.t2SkelSets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨sk, hok, rfl⟩
    _ ≤ ∑ B ∈ G.t2SkelSets G.D (G.D - 1 + a0) (G.D - 1 + a1) (hs a1) (a1 + 2 - G.D) κ cH,
          prob (bernProd q) (fun E => ∀ c ∈ B, S.bad E c) := prob_exists_le hP _ _
    _ ≤ G.t2CountCol a0 a1 κ cH εf := by
        refine Finset.sum_le_sum fun B hB => hH B ?_ ?_
        · simp only [S3Geom.t2SkelSets, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          obtain ⟨sk, hok, rfl⟩ := hB
          intro c hc
          exact hok.2.2.2.2.2.1 c (List.mem_toFinset.1 hc)
        · simp only [S3Geom.t2SkelSets, Finset.mem_filter, Finset.mem_univ, true_and] at hB
          obtain ⟨sk, hok, rfl⟩ := hB
          intro c hc c' hc' hne
          exact pairwise_sym_mem (fun x y h => by rw [G.blockDist_comm]; exact h) hok.2.2.2.2.2.2
            (List.mem_toFinset.1 hc) (List.mem_toFinset.1 hc') hne

end Stage1

namespace S3Fam

variable (fam : S3Fam)

/-- **H2DCol** (the 2D lemma with per-block levels): on every code with `n_x ≥ 5`, `n_y ≥ nyMin`, Hypothesis (H)
with the levels `epsB κ_e ε_b` (edge columns at `κ_e ε_b`, bulk at `ε_b`) bounds the failure probability. -/
def H2DCol (dec : DecoderFamily fam.L) (K : BoundConsts) (q κe εb : ℝ) : Prop :=
  ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
    (fam.stage1 nx ny (by omega) hny1).HypHCol q ((fam.geom nx ny (by omega) hny1).epsB κe εb) →
      pFailCorr (bernProd q) (psyn (nx * fam.L - 1) (ny * fam.L - 1)) (pcls (nx * fam.L - 1) (ny * fam.L - 1))
        (dec nx ny) ≤ K.eval nx ny

/-- The T1 term with per-block levels. -/
def H2D_T1Col (a0 a1 : ℕ) (K : BoundConsts) (q κe εb : ℝ) : Prop :=
  ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
    (fam.stage1 nx ny (by omega) hny1).HypHCol q ((fam.geom nx ny (by omega) hny1).epsB κe εb) →
      prob (bernProd q) (fun E => (fam.stage1 nx ny (by omega) hny1).T1 a0 a1 E) ≤
        K.C1 * nx * Real.exp (-K.s1 * ((ny : ℝ) - K.H0))

/-- The T2 event term with per-block levels. -/
def H2D_T2evCol (a0 a1 : ℕ) (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (K : BoundConsts) (q κe εb : ℝ) : Prop :=
  ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
    (fam.stage1 nx ny (by omega) hny1).HypHCol q ((fam.geom nx ny (by omega) hny1).epsB κe εb) →
      prob (bernProd q) (fun E => (fam.stage1 nx ny (by omega) hny1).T2ev a0 a1 (Z nx ny (by omega) hny1) E ∧
          ¬ (fam.stage1 nx ny (by omega) hny1).T1 a0 a1 E) ≤
        K.C2 * nx * Real.exp (-K.s2 * ((ny : ℝ) - K.H0))

/-- The T2 term with per-block levels. -/
def H2D_T2Col (a0 a1 : ℕ) (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (K : BoundConsts) (q κe εb : ℝ) : Prop :=
  ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
    (fam.stage1 nx ny (by omega) hny1).HypHCol q ((fam.geom nx ny (by omega) hny1).epsB κe εb) →
      prob (bernProd q) (fun E => failsOn (fam.S3decFam a0 a1 Z nx ny) E ∧
          ¬ (fam.stage1 nx ny (by omega) hny1).T1 a0 a1 E) ≤
        K.C2 * nx * Real.exp (-K.s2 * ((ny : ℝ) - K.H0))

/-- The split with per-block levels: `H2D_T1Col ∧ H2D_T2Col ⟹ H2DCol` for S3'. -/
theorem h2dCol_of_split (a0 a1 : ℕ)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (K : BoundConsts) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h1 : fam.H2D_T1Col a0 a1 K q κe εb)
    (h2 : fam.H2D_T2Col a0 a1 Z K q κe εb) : fam.H2DCol (fam.S3decFam a0 a1 Z) K q κe εb := by
  intro nx ny hnx hny hny1 hH
  rw [pFailCorr_eq_prob]
  refine (prob_le_add (bernProd_nonneg hq0 hq1) _
    (fun E => (fam.stage1 nx ny (by omega) hny1).T1 a0 a1 E)).trans ?_
  have e1 := h1 nx ny hnx hny hny1 hH
  have e2 := h2 nx ny hnx hny hny1 hH
  simp only [BoundConsts.eval]
  linarith

/-- The T2 term from the T2 event (Lemma C), with per-block levels. -/
theorem h2dT2Col_of_T2ev {a0 a1 : ℕ} (ha0 : 2 ≤ a0)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny)) (K : BoundConsts)
    {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : fam.H2D_T2evCol a0 a1 Z K q κe εb) :
    fam.H2D_T2Col a0 a1 Z K q κe εb := by
  intro nx ny hnx hny hny1 hH
  refine le_trans (prob_mono (bernProd_nonneg hq0 hq1) fun E hE => ⟨?_, hE.2⟩) (h nx ny hnx hny hny1 hH)
  have hfail := hE.1
  unfold S3decFam at hfail
  rw [dite_eq_left (⟨by omega, hny1⟩ : 1 ≤ nx ∧ 1 ≤ ny)] at hfail
  exact (fam.stage1 nx ny (by omega) hny1).T2ev_of_fails ha0 _ hfail

/-- The T1 term from routes and the T1 count with per-block levels. -/
theorem h2dT1Col_of_routes (a0 a1 : ℕ) (K : BoundConsts) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hKs : fam.R / fam.L + 1 ≤ Stage1.hs a1) (hex : fam.T1RouteExists a0 a1 K)
    (hcount : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (_hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).routeCountCol a0 a1 ((fam.geom nx ny (by omega) hny1).epsB κe εb) ≤
        K.C1 * nx * Real.exp (-K.s1 * ((ny : ℝ) - K.H0))) :
    fam.H2D_T1Col a0 a1 K q κe εb :=
  fun nx ny hnx hny hny1 hH =>
    ((fam.stage1 nx ny (by omega) hny1).prob_T1_le_routeCountCol a0 a1 hq0 hq1 hKs (hex nx ny hnx hny hny1)
      hH).trans (hcount nx ny hnx hny hny1)

/-- The T2 event term from skeletons and the T2 count with per-block levels. -/
theorem h2dT2evCol_of_count (a0 a1 : ℕ)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny)) (κ cH : ℝ)
    (K : BoundConsts) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hex : fam.T2SkelExists a0 a1 Z κ cH K)
    (hcount : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (_hny : K.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).t2CountCol a0 a1 κ cH ((fam.geom nx ny (by omega) hny1).epsB κe εb) ≤
        K.C2 * nx * Real.exp (-K.s2 * ((ny : ℝ) - K.H0))) :
    fam.H2D_T2evCol a0 a1 Z K q κe εb :=
  fun nx ny hnx hny hny1 hH =>
    ((fam.stage1 nx ny (by omega) hny1).prob_T2ev_le_t2CountCol a0 a1 _ κ cH hq0 hq1 (hex nx ny hnx hny hny1)
      hH).trans (hcount nx ny hnx hny hny1)

end S3Fam

/-- The constants of the bound proved with the edge columns at `3 ε_b`, `ε_b = 3.29e-4`. -/
noncomputable def constsTE : BoundConsts := ⟨40, 0.1, 4.09e4, 0.015, 40, 41⟩

namespace S3Fam

variable (fam : S3Fam)

/-- **The 2D lemma at `κ_e = 3`, `ε_b = 3.29e-4`** (`D = 6`, `L ≥ 2`), with the constants `constsTE`. -/
theorem h2dCol_TE (hD : 4 + 2 * fam.R / fam.L = 6) (hL2 : 2 ≤ fam.L)
    (Z : ∀ (nx ny : ℕ) (hnx : 1 ≤ nx) (hny : 1 ≤ ny), Solver (fam.geom nx ny hnx hny))
    (hw0 : ∀ nx ny hnx hny e, 0 ≤ (Z nx ny hnx hny).wt e)
    (hwb : ∀ nx ny hnx hny e, S3Geom.isBulk e → 0.98 ≤ (Z nx ny hnx hny).wt e ∧ (Z nx ny hnx hny).wt e ≤ 1.02)
    (hwh : ∀ nx ny hnx hny x, (Z nx ny hnx hny).wt (.bot x) ≤ 1.02 ∧ (Z nx ny hnx hny).wt (.top x) ≤ 1.02)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : fam.H2DCol (fam.S3decFam 5 16 Z) constsTE q 3 3.29e-4 := by
  have hcH : 2 * 1.02 / (0.98 * (fam.L : ℝ)) ≤ 1.05 := by
    have hL : (2 : ℝ) ≤ fam.L := by exact_mod_cast hL2
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcount2 : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : constsTE.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).t2CountCol 5 16 (1.02 / 0.98) (2 * 1.02 / (0.98 * fam.L))
        ((fam.geom nx ny (by omega) hny1).epsB 3 3.29e-4) ≤
        constsTE.C2 * nx * Real.exp (-constsTE.s2 * ((ny : ℝ) - constsTE.H0)) := by
    intro nx ny hnx hny hny1
    have h := (fam.geom nx ny (by omega) hny1).t2CountCol_leTE hD (κ := 1.02 / 0.98)
      (cH := 2 * 1.02 / (0.98 * fam.L)) (by norm_num) (by norm_num) hcH
    simpa [constsTE] using h
  have hT2ev := fam.h2dT2evCol_of_count 5 16 Z (1.02 / 0.98) (2 * 1.02 / (0.98 * fam.L)) constsTE hq0 hq1
    (fam.t2SkelExists constsTE (by norm_num) hD.le (by norm_num) Z (wmin := 0.98) (wmax := 1.02) (wh := 1.02)
      (by norm_num) (by norm_num) (by norm_num) hw0
      (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).1) (fun nx ny hnx hny e he => (hwb nx ny hnx hny e he).2)
      (fun nx ny hnx hny x => (hwh nx ny hnx hny x).1) (fun nx ny hnx hny x => (hwh nx ny hnx hny x).2))
    hcount2
  have hT2 := fam.h2dT2Col_of_T2ev (by norm_num) Z constsTE hq0 hq1 hT2ev
  have hcount1 : ∀ (nx ny : ℕ) (hnx : 5 ≤ nx) (hny : constsTE.nyMin ≤ ny) (hny1 : 1 ≤ ny),
      (fam.geom nx ny (by omega) hny1).routeCountCol 5 16 ((fam.geom nx ny (by omega) hny1).epsB 3 3.29e-4) ≤
        constsTE.C1 * nx * Real.exp (-constsTE.s1 * ((ny : ℝ) - constsTE.H0)) := by
    intro nx ny hnx hny hny1
    have h := (fam.geom nx ny (by omega) hny1).routeCountCol_leTE hD
    have hx : 0 ≤ Real.exp (-0.1 * ((ny : ℝ) - 40)) := (Real.exp_pos _).le
    have hn : (0 : ℝ) ≤ nx := Nat.cast_nonneg _
    simp only [constsTE]
    show _ ≤ 40 * (nx : ℝ) * Real.exp (-0.1 * ((ny : ℝ) - 40))
    have h' : ((fam.geom nx ny (by omega) hny1).nx : ℝ) = nx := rfl
    have h'' : ((fam.geom nx ny (by omega) hny1).ny : ℝ) = ny := rfl
    rw [h', h''] at h
    have hc : (nx : ℝ) * 10 * 3.917 ≤ 40 * nx := by nlinarith
    calc _ ≤ (nx : ℝ) * 10 * 3.917 * Real.exp (-0.1 * ((ny : ℝ) - 40)) := h
      _ ≤ 40 * (nx : ℝ) * Real.exp (-0.1 * ((ny : ℝ) - 40)) := mul_le_mul_of_nonneg_right hc hx
  have hT1 := fam.h2dT1Col_of_routes 5 16 constsTE hq0 hq1 (fam.kc_le_hs_of_D (a0 := 5) hD.le (by norm_num))
    (fam.t1RouteExists constsTE (by norm_num) hD.le (by norm_num)) hcount1
  exact fam.h2dCol_of_split 5 16 Z constsTE hq0 hq1 hT1 hT2

/-- **HstatKCol** (the statistical input with per-type levels): the bulk reference block (type `K + 1`) has bad
probability at most `ε_b`, every edge reference block at most `κ_e ε_b`. -/
def HstatKCol (K : ℕ) (q κe εb : ℝ) : Prop :=
  ∀ t : Fin (2 * K + 3), prob (bernProd q) (fun E => (fam.refStage1K K).bad E (fam.refBlockK K t)) ≤
    if t.val = K + 1 then εb else κe * εb

/-- The level of a type of width 2 is the level of the column. -/
theorem typeLevel_eq {nx x : ℕ} (hx : x < nx) (κe εb : ℝ) :
    (if (refColK 2 nx x).val = 2 + 1 then εb else κe * εb) = S3Geom.epsC nx κe εb (x : ℤ) := by
  unfold S3Geom.epsC
  rcases refColK_cases (K := 2) hx with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [ite_eq_right (by omega), ite_eq_left (Or.inl (by omega))]
  · rw [ite_eq_right (by omega), ite_eq_left (Or.inr (by omega))]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-- **Theorem A with per-type levels** (seven types of width 2): `H2DCol`, `HtypeK 2` and `HstatKCol 2` give Theorem
A for `n_x ≥ n0`, for every `n0 ≥ 6`. -/
theorem theoremA_of_hypsKCol (n0 : ℕ) (hn0 : 6 ≤ n0) (dec : DecoderFamily fam.L) (BK : BoundConsts)
    {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hK : 7 ≤ BK.nyMin) (h2d : fam.H2DCol dec BK q κe εb)
    (htype : fam.HtypeK 2 q) (hstat : fam.HstatKCol 2 q κe εb) : TheoremAN n0 BK q fam.L dec := by
  intro nx ny hnx hny
  refine h2d nx ny (by omega) hny (by omega) ?_
  refine Stage1.hypHCol_of_block_bound _ hq0 hq1 fun c hc => ?_
  rw [htype nx ny (by omega) (by omega) c hc]
  refine (hstat _).trans (le_of_eq ?_)
  exact typeLevel_eq c.1.isLt κe εb

/-- **Theorem B with per-type levels** (seven types of width 2), for any `q* ≤ 1/2`. -/
theorem theoremB_of_hypsKCol (n0 : ℕ) (hn0 : 6 ≤ n0) (dec : DecoderFamily fam.L) (BK : BoundConsts)
    {qs κe εb : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hK : 7 ≤ BK.nyMin) (h2d : fam.H2DCol dec BK qs κe εb)
    (htype : fam.HtypeK 2 qs) (hstat : fam.HstatKCol 2 qs κe εb) {q : ℝ} (hq : q ≤ qs) {W H : ℕ} (hW : 1 ≤ W)
    (hH : BK.nyMin * fam.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ BK.eval (nxOfN n0 fam.L W) (nyOf fam.L H) :=
  theoremB_of_theoremAN n0 BK hqs0 hqs fam.hL dec
    (fam.theoremA_of_hypsKCol n0 hn0 dec BK hqs0 (by linarith) hK h2d htype hstat) hq hW hH

/-- **Square codes with per-type levels**: for every `q ∈ [0, q*]` the ML failure probability of the square planar
code of side `H` tends to `0`. -/
theorem pML_square_tendsto_zeroKCol (n0 : ℕ) (hn0 : 6 ≤ n0) (dec : DecoderFamily fam.L) (BK : BoundConsts)
    (hC1 : 0 ≤ BK.C1) (hC2 : 0 ≤ BK.C2) (hs1 : 0 < BK.s1) (hs2 : 0 < BK.s2) {qs κe εb : ℝ} (hqs0 : 0 ≤ qs)
    (hqs : qs ≤ 1 / 2) (hK : 7 ≤ BK.nyMin) (h2d : fam.H2DCol dec BK qs κe εb) (htype : fam.HtypeK 2 qs)
    (hstat : fam.HstatKCol 2 qs κe εb) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ qs) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (evalN_tendsto_zero BK hC1 hC2 hs1 hs2 n0 fam.hL)
    (Eventually.of_forall fun H => pMLPlanar_nonneg _ _ hq0 (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (BK.nyMin * fam.L + 1)] with H hH
  exact fam.theoremB_of_hypsKCol n0 hn0 dec BK hqs0 hqs hK h2d htype hstat hq (by omega) (by omega)

end S3Fam

/-- **The bound at q = 0.104 with the edge columns at three times the bulk level**: for the stage-1 program, V6,
`Hcov`, `D = 4 + ⌊2R/L⌋ = 6`, `L ≥ 2` and `HstatKCol 2 0.104 3 3.29e-4` (the bulk reference block bad with
probability at most `3.29e-4`, the six edge reference blocks at most `9.87e-4`) give, for every `q ≤ 0.104`, `W ≥ 1`,
`H ≥ 41 L`: `P_ML,q(fail; W, H) ≤ 40 n_x e^{-0.1 (n_y - 40)} + 4.09·10⁴ n_x e^{-0.015 (n_y - 40)}`,
`n_x = max(6, ⌈W/L⌉)`, `n_y = ⌊H/L⌋`. -/
theorem theoremB_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.104 3 3.29e-4)
    {q : ℝ} (hq : q ≤ 0.104) {W H : ℕ} (hW : 1 ≤ W) (hH : 41 * sp.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤
      40 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.1 * ((nyOf sp.L H : ℝ) - 40)) +
        4.09e4 * (nxOfN 6 sp.L W : ℝ) * Real.exp (-0.015 * ((nyOf sp.L H : ℝ) - 40)) :=
  (sp.toFam hV6).theoremB_of_hypsKCol 6 le_rfl (S3Fam.S3decFam _ 5 16 fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
    constsTE (by norm_num) (by norm_num) (by norm_num [constsTE])
    ((sp.toFam hV6).h2dCol_TE hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
      (fun _ _ _ _ _ => zero_le_one)
      (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (by norm_num) (by norm_num))
    ((sp.toFam hV6).htype_of_hcovK 2 ((sp.toFam hV6).kc_eq_two_of_D hD) hcov 0.104) hstat hq hW hH

/-- **The threshold at q = 0.104 with the edge columns at three times the bulk level** (square codes): under the
hypotheses of `theoremB_q104_TE`, for every `q ∈ [0, 0.104]` the ML failure probability tends to `0`. -/
theorem threshold_q104_TE (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6) (hL2 : 2 ≤ sp.L)
    (hcov : (sp.toFam hV6).Hcov) (hstat : (sp.toFam hV6).HstatKCol 2 0.104 3 3.29e-4) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 0.104) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) :=
  (sp.toFam hV6).pML_square_tendsto_zeroKCol 6 le_rfl
    (S3Fam.S3decFam _ 5 16 fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1) constsTE
    (by norm_num [constsTE]) (by norm_num [constsTE]) (by norm_num [constsTE]) (by norm_num [constsTE])
    (by norm_num) (by norm_num) (by norm_num [constsTE])
    ((sp.toFam hV6).h2dCol_TE hD hL2 (fun nx ny hnx hny => S3Geom.minSolver _ fun _ => 1)
      (fun _ _ _ _ _ => zero_le_one)
      (fun _ _ _ _ _ _ => ⟨by show (0.98 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (fun _ _ _ _ _ => ⟨by show (1 : ℝ) ≤ 1.02; norm_num, by show (1 : ℝ) ≤ 1.02; norm_num⟩)
      (by norm_num) (by norm_num))
    ((sp.toFam hV6).htype_of_hcovK 2 ((sp.toFam hV6).kc_eq_two_of_D hD) hcov 0.104) hstat hq0 hq

end QECML
