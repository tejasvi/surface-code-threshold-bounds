import QECML.S3.TypesK
import QECML.CPSeq

/-!
# Certified conclusions under a sequential design, for `2K + 3` types

`certified_seqK`: any conclusion that follows from `HstatK K q ε` (for example Theorem B or the threshold) holds, or a
sequential design accepts with probability at most `(2K + 3) |J| α`. The design looks at each type after `n j`
samples (looks `j : J`) and accepts a type at a look whose count is at most `k j`; `F(k j; n j, ε) ≤ α` for every
look; the count `Kc t j` of type `t` at look `j` is Binomial(`n j`, the true reference rate of type `t`) (`hlaw`,
marginals only). The looks, sample sizes, cutoffs and level are parameters, which a registered design fixes.

* `S3Fam.refRateK`: the true bad probability at rate `q` of the reference block of type `t`.
* `S3Fam.certified_seqK_iut`: the same with the bound `|J| α` (intersection–union: when the conclusion fails, the
  design accepts only if a type whose true rate exceeds `ε` is accepted at some look).
-/

open Finset Classical

namespace QECML

namespace S3Fam

variable (fam : S3Fam)

/-- The true bad probability at rate `q` of the reference block of type `t` (column `t`, row `K + 1` of the
`(2K + 3) × (2K + 3)` reference code). -/
noncomputable def refRateK (K : ℕ) (q : ℝ) (t : Fin (2 * K + 3)) : ℝ :=
  prob (bernProd q) (fun E => (fam.refStage1K K).bad E (fam.refBlockK K t))

theorem refRateK_le_one (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Fin (2 * K + 3)) :
    fam.refRateK K q t ≤ 1 := by
  unfold refRateK prob
  calc (∑ E, if (fam.refStage1K K).bad E (fam.refBlockK K t) then bernProd q E else 0)
      ≤ ∑ E, bernProd q E := Finset.sum_le_sum fun E _ => by
        split_ifs
        · exact le_rfl
        · exact bernProd_nonneg hq0 hq1 E
    _ = 1 := sum_bernProd _

/-- **Certified conclusion under a sequential design**: a conclusion `C` that follows from `HstatK K q ε` holds, or
the design that accepts every type at some look accepts with probability at most `(2K + 3) |J| α`. -/
theorem certified_seqK (K : ℕ) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {C : Prop} (hC : fam.HstatK K q ε → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ j, binomCDF (n j) (k j) ε ≤ α) :
    C ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k j) then P ω else 0) ≤ ((2 * K + 3 : ℕ) : ℝ) * Fintype.card J * α := by
  by_cases hstat : fam.HstatK K q ε
  · exact Or.inl (hC hstat)
  · refine Or.inr ?_
    have hex : ∃ t, ε < fam.refRateK K q t := by
      unfold S3Fam.HstatK at hstat
      push Not at hstat
      obtain ⟨t, ht⟩ := hstat
      exact ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    have h := cert_confidence_seq_unif P hP n k hk Kc (fam.refRateK K q) (fun t => fam.refRateK_le_one K hq0 hq1 t)
      hlaw hε0 hε1 hcp
    rw [Fintype.card_fin] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, ∃ j, Kc t j ω ≤ k j
    · rw [ite_eq_left hacc, ite_eq_left ⟨hacc, t0, ht0⟩]
    · rw [ite_eq_right hacc, ite_eq_right fun h' => hacc h'.1]

/-- **Certified conclusion under a sequential design, intersection–union form**: a conclusion `C` that follows from
`HstatK K q ε` holds, or the design that accepts every type at some look accepts with probability at most `|J| α`. If
`C` fails, some type has a true reference rate above `ε`, and the design accepts only if that type is accepted at
some look (`cert_confidence_seq_iut_unif`). -/
theorem certified_seqK_iut (K : ℕ) {q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {C : Prop} (hC : fam.HstatK K q ε → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ j, binomCDF (n j) (k j) ε ≤ α) :
    C ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k j) then P ω else 0) ≤ Fintype.card J * α := by
  by_cases hstat : fam.HstatK K q ε
  · exact Or.inl (hC hstat)
  · refine Or.inr ?_
    have hex : ∃ t, ε < fam.refRateK K q t := by
      unfold S3Fam.HstatK at hstat
      push Not at hstat
      obtain ⟨t, ht⟩ := hstat
      exact ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    have h := cert_confidence_seq_iut_unif P hP n k hk Kc (fam.refRateK K q)
      (fun t => fam.refRateK_le_one K hq0 hq1 t) hlaw hε0 hε1 hcp ht0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, ∃ j, Kc t j ω ≤ k j
    · rw [ite_eq_left hacc, ite_eq_left hacc]
    · rw [ite_eq_right hacc, ite_eq_right hacc]

end S3Fam

end QECML
