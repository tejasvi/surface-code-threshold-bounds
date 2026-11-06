import QECML.S3.Hypotheses

/-!
# Block types for a window radius with `K = ⌊R/L⌋ + 1`, and Theorem A/B for `n_x ≥ 2K + 2`

For `R < K L` the bad event of a block reads the errors within `K + 1` block columns of it, so a sampled block has
one of `2K + 3` column types: `L0, …, LK` (its own window, or that of a block of `N_1`, clipped by the left side),
the bulk, and `RK, …, R0` mirrored (`K = 1`: the five types L0, L1, bulk, R1, R0 of `QECML.S3.Hypotheses`; `K = 2`:
seven types). The reference code has `(2K + 3) × (2K + 3)` blocks, and the reference block of type `t` is
`(t, K + 1)`. A code with `n_x ≥ 2K + 2` block columns has no column clipped from both sides (for `n_x = 2K + 2` it has
no bulk column).

* `refColK K nx a`: the type of block column `a` of a code with `n_x` block columns.
* `S3Fam.HtypeK K q` (deterministic hypothesis; derived from translation covariance in `QECML.S3.TypeFromCovK`):
  every sampled block of every code with `n_x ≥ 2K + 2`, `n_y ≥ 2K + 3` has the bad probability of its type's
  reference block.
* `S3Fam.HstatK K q ε` (the statistical input): the `2K + 3` reference blocks have bad probability at most `ε`.
* `TheoremAN n0`, `nxOfN n0`, `theoremB_of_theoremAN`: Theorem A for `n_x ≥ n0` and its reduction to Theorem B with
  `n_x = max(n0, ⌈W/L⌉)` (`QECML.TheoremB` is the case `n0 = 5`).
* `S3Fam.theoremA_of_hypsK`, `S3Fam.theoremB_of_hypsK`: the 2D lemma (`H2D`), `HtypeK` and `HstatK` give Theorem A
  for `n_x ≥ n0` whenever `n0 ≥ 5` and `n0 ≥ 2K + 2`, and Theorem B with `n_x = max(n0, ⌈W/L⌉)`.
-/

namespace QECML

/-- The type of block column `a` of a code with `n_x` block columns, for `2K + 3` types: `a` for `a ≤ K` (L0 … LK),
`2K + 2 - (n_x - 1 - a)` for `n_x - 1 - a ≤ K` (RK … R0), and `K + 1` (bulk) otherwise. -/
def refColK (K nx a : ℕ) : Fin (2 * K + 3) :=
  if h : a ≤ K then ⟨a, by omega⟩
  else if h2 : nx ≤ a + K + 1 then ⟨2 * K + 2 - (nx - 1 - a), by omega⟩
  else ⟨K + 1, by omega⟩

theorem refColK_cases {K nx a : ℕ} (ha : a < nx) :
    ((refColK K nx a).val = a ∧ a ≤ K) ∨
      ((refColK K nx a).val + (nx - 1 - a) = 2 * K + 2 ∧ K < a ∧ nx ≤ a + K + 1) ∨
        ((refColK K nx a).val = K + 1 ∧ K < a ∧ a + K + 1 < nx) := by
  unfold refColK
  split_ifs with h1 h2
  · left; exact ⟨rfl, h1⟩
  · right; left; refine ⟨?_, by omega, h2⟩; show 2 * K + 2 - (nx - 1 - a) + (nx - 1 - a) = 2 * K + 2; omega
  · right; right; exact ⟨rfl, by omega, by omega⟩

/-- Theorem A for `n_x ≥ n0`. -/
def TheoremAN (n0 : ℕ) (K : BoundConsts) (qstar : ℝ) (L : ℕ) (dec : DecoderFamily L) : Prop :=
  ∀ nx ny : ℕ, n0 ≤ nx → K.nyMin ≤ ny →
    pFailCorr (bernProd qstar) (psyn (nx * L - 1) (ny * L - 1)) (pcls (nx * L - 1) (ny * L - 1)) (dec nx ny) ≤
      K.eval nx ny

/-- Block columns `n_x = max(n0, ⌈W/L⌉)`. -/
def nxOfN (n0 L W : ℕ) : ℕ := max n0 ((W + L - 1) / L)

theorem le_nxOfN_mul (n0 : ℕ) {L W : ℕ} (hL : 1 ≤ L) : W ≤ nxOfN n0 L W * L := by
  have h1 : W + L - 1 < (W + L - 1) / L * L + L := Nat.lt_div_mul_add (by omega)
  have h2 : (W + L - 1) / L * L ≤ nxOfN n0 L W * L := Nat.mul_le_mul_right L (le_max_right _ _)
  omega

/-- **Theorem B from Theorem A for `n_x ≥ n0`.** -/
theorem theoremB_of_theoremAN (n0 : ℕ) (K : BoundConsts) {qstar : ℝ} (hqs0 : 0 ≤ qstar) (hqs : qstar ≤ 1 / 2)
    {L : ℕ} (hL : 1 ≤ L) (dec : DecoderFamily L) (hA : TheoremAN n0 K qstar L dec) {q : ℝ} (hq : q ≤ qstar)
    {W H : ℕ} (hW : 1 ≤ W) (hH : K.nyMin * L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ K.eval (nxOfN n0 L W) (nyOf L H) := by
  set nx := nxOfN n0 L W
  set ny := nyOf L H
  have hnx0 : n0 ≤ nx := le_max_left _ _
  have hWnx : W ≤ nx * L := le_nxOfN_mul n0 hL
  have hnyH : ny * L ≤ H := Nat.div_mul_le_self H L
  have hny : K.nyMin ≤ ny := (Nat.le_div_iff_mul_le (by omega)).2 hH
  calc pMLPlanar (W - 1) (H - 1) q
      ≤ pMLPlanar (W - 1) (H - 1) qstar := pMLPlanar_mono_q _ _ hq hqs
    _ ≤ pMLPlanar (nx * L - 1) (ny * L - 1) qstar :=
        pMLPlanar_mono_size (by omega) (by omega) hqs0 (by linarith)
    _ ≤ pFailCorr (bernProd qstar) (psyn (nx * L - 1) (ny * L - 1)) (pcls (nx * L - 1) (ny * L - 1))
          (dec nx ny) :=
        pML_le_pFailCorr _ _ (pcls _ _) (bernProd_nonneg hqs0 (by linarith)) _
    _ ≤ K.eval nx ny := hA nx ny hnx0 hny

namespace S3Fam

variable (fam : S3Fam)

/-- The reference code of `(2K + 3) × (2K + 3)` blocks. -/
abbrev refGeomK (K : ℕ) : S3Geom := fam.geom (2 * K + 3) (2 * K + 3) (by omega) (by omega)

/-- The stage-1 rule on the reference code. -/
abbrev refStage1K (K : ℕ) : Stage1 (fam.refGeomK K) := fam.stage1 (2 * K + 3) (2 * K + 3) (by omega) (by omega)

/-- The reference block of type `t`: column `t`, row `K + 1`. -/
def refBlockK (K : ℕ) (t : Fin (2 * K + 3)) : (fam.refGeomK K).Block :=
  (t, ⟨K + 1, by show K + 1 < 2 * K + 3; omega⟩)

/-- **HtypeK** (deterministic hypothesis): every block in the sampled rows of every code with `n_x ≥ 2K + 2`,
`n_y ≥ 2K + 3` has the bad probability of its type's reference block. -/
def HtypeK (K : ℕ) (q : ℝ) : Prop :=
  ∀ (nx ny : ℕ) (hnx : 2 * K + 2 ≤ nx) (hny : 2 * K + 3 ≤ ny) (c : (fam.geom nx ny (by omega) (by omega)).Block),
    (fam.geom nx ny (by omega) (by omega)).sampledRow c →
    prob (bernProd q) (fun E => (fam.stage1 nx ny (by omega) (by omega)).bad E c) =
      prob (bernProd q) (fun E => (fam.refStage1K K).bad E (fam.refBlockK K (refColK K nx c.1.val)))

/-- **HstatK** (the statistical input): the `2K + 3` reference blocks have bad probability at most `ε` at rate
`q`. -/
def HstatK (K : ℕ) (q ε : ℝ) : Prop :=
  ∀ t : Fin (2 * K + 3), prob (bernProd q) (fun E => (fam.refStage1K K).bad E (fam.refBlockK K t)) ≤ ε

/-- **Theorem A from the named hypotheses**, for `2K + 3` types: the 2D lemma, `HtypeK` and `HstatK` give Theorem A
for `n_x ≥ n0`, for every `n0 ≥ 5` with `n0 ≥ 2K + 2`. -/
theorem theoremA_of_hypsK (K n0 : ℕ) (h5 : 5 ≤ n0) (hn0 : 2 * K + 2 ≤ n0) (dec : DecoderFamily fam.L)
    (BK : BoundConsts) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hK : 2 * K + 3 ≤ BK.nyMin) (h2d : fam.H2D dec BK q ε)
    (htype : fam.HtypeK K q) (hstat : fam.HstatK K q ε) : TheoremAN n0 BK q fam.L dec := by
  intro nx ny hnx hny
  refine h2d nx ny (by omega) hny (by omega) ?_
  refine Stage1.hypH_of_block_bound _ hq0 hq1 fun c hc => ?_
  rw [htype nx ny (by omega) (by omega) c hc]
  exact hstat _

/-- **Theorem B from the named hypotheses**, for `2K + 3` types and any `q* ≤ 1/2`: for `q ≤ q*`, `W ≥ 1` and
`H ≥ nyMin L`, the ML failure probability is at most the bound at `(max(n0, ⌈W/L⌉), ⌊H/L⌋)`, for every `n0 ≥ 5`
with `n0 ≥ 2K + 2`. -/
theorem theoremB_of_hypsK (K n0 : ℕ) (h5 : 5 ≤ n0) (hn0 : 2 * K + 2 ≤ n0) (dec : DecoderFamily fam.L)
    (BK : BoundConsts) {qs ε : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hK : 2 * K + 3 ≤ BK.nyMin)
    (h2d : fam.H2D dec BK qs ε) (htype : fam.HtypeK K qs) (hstat : fam.HstatK K qs ε) {q : ℝ} (hq : q ≤ qs)
    {W H : ℕ} (hW : 1 ≤ W) (hH : BK.nyMin * fam.L ≤ H) :
    pMLPlanar (W - 1) (H - 1) q ≤ BK.eval (nxOfN n0 fam.L W) (nyOf fam.L H) :=
  theoremB_of_theoremAN n0 BK hqs0 hqs fam.hL dec
    (fam.theoremA_of_hypsK K n0 h5 hn0 dec BK hqs0 (by linarith) hK h2d htype hstat) hq hW hH

end S3Fam

end QECML
