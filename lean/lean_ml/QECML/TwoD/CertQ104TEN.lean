import QECML.TwoD.ThresholdWidthQ104TE

/-!
# The q = 0.104 certified statements with per-type sample sizes

`theoremB_certified_q104_TE_seq` (`CertQ104TE`) and `threshold_q104_TE_general_certified_seq`
(`ThresholdWidthQ104TE`) take one sample size `n j` per look for all seven types. The design registered for q = 0.104
samples the bulk type and the six edge types at different sizes. This module states the same
results with a sample size `n t j` per type and look. The proof is the same intersection–union argument: it uses only
the looks of a type whose true rate exceeds its level.

* `cert_confidence_seq_iut_typedN`: intersection–union with per-type levels, cutoffs and sample sizes.
* `S3Fam.certified_seqKCol_iutN`: a conclusion that follows from `HstatKCol K q κe εb` holds, or the design that
  accepts every type at some look accepts with probability at most `|J| α`, when `F(k t j; n t j, level t) ≤ α` for
  every type and look.
* `theoremB_certified_q104_TE_seqN`, `threshold_q104_TE_general_certified_seqN`: the conclusions `TheoremQ104TEConcl`
  and `ThresholdConclQ104TE`, certified under a sequential design with per-type sample sizes.
-/

open Finset Classical

namespace QECML

/-- **Intersection–union with per-type levels, cutoffs and sample sizes**: if the count `K t j` of type `t` at look `j`
is Binomial(`n t j`, `ε t`) (`hlaw`, marginals only), `F(k t0 j; n t0 j, εs t0) ≤ α j` at every look and the type `t0`
has true rate above its level `εs t0`, then the probability of accepting every type at some look is at most
`Σ_j α j`. -/
theorem cert_confidence_seq_iut_typedN {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : T → J → ℕ) (k : T → J → ℕ) (hk : ∀ t j, k t j < n t j) (K : T → J → Ω → ℕ)
    (ε : T → ℝ) (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n t j - m))
    (εs : T → ℝ) (hεs0 : ∀ t, 0 ≤ εs t) (hεs1 : ∀ t, εs t ≤ 1) (α : J → ℝ)
    (hcp : ∀ t j, binomCDF (n t j) (k t j) (εs t) ≤ α j) {t0 : T} (ht0 : εs t0 < ε t0) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k t j) then P ω else 0) ≤ ∑ j, α j := by
  have h := cp_confidence_gen (I := J) P hP (n t0) (k t0) (hk t0) (fun j => K t0 j) (fun _ => ε t0)
    (fun _ => hε t0) (fun j m => hlaw t0 j m) (hεs0 t0) (hεs1 t0) α (hcp t0)
  refine le_trans (Finset.sum_le_sum fun ω _ => ?_) h
  by_cases hacc : ∀ t, ∃ j, K t j ω ≤ k t j
  · obtain ⟨j, hj⟩ := hacc t0
    have h2 : ∃ i, εs t0 < ε t0 ∧ K t0 i ω ≤ k t0 i := ⟨j, ht0, hj⟩
    rw [ite_eq_left hacc, ite_eq_left h2]
  · rw [ite_eq_right hacc]
    split_ifs
    · exact hP ω
    · exact le_rfl

namespace S3Fam

variable (fam : S3Fam)

/-- **Certified conclusion with per-type levels and sample sizes, intersection–union form**: a conclusion `C` that
follows from `HstatKCol K q κe εb` holds, or the design that accepts every type at some look accepts with probability
at most `|J| α`, when `F(k t j; n t j, level t) ≤ α` for every type and look. -/
theorem certified_seqKCol_iutN (K : ℕ) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl0 : ∀ t, 0 ≤ levelKCol K κe εb t) (hl1 : ∀ t, levelKCol K κe εb t ≤ 1)
    {C : Prop} (hC : fam.HstatKCol K q κe εb → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin (2 * K + 3) → J → ℕ) (k : Fin (2 * K + 3) → J → ℕ)
    (hk : ∀ t j, k t j < n t j) (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n t j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n t j) (k t j) (levelKCol K κe εb t) ≤ α) :
    C ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ Fintype.card J * α := by
  by_cases hstat : fam.HstatKCol K q κe εb
  · exact Or.inl (hC hstat)
  · refine Or.inr ?_
    have hex : ∃ t, levelKCol K κe εb t < fam.refRateK K q t := by
      unfold S3Fam.HstatKCol at hstat
      push Not at hstat
      obtain ⟨t, ht⟩ := hstat
      exact ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    have h := cert_confidence_seq_iut_typedN P hP n k hk Kc (fam.refRateK K q)
      (fun t => fam.refRateK_le_one K hq0 hq1 t) hlaw (levelKCol K κe εb) hl0 hl1 (fun _ => α) hcp ht0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) (h.trans (le_of_eq ?_))
    · by_cases hacc : ∀ t, ∃ j, Kc t j ω ≤ k t j
      · rw [ite_eq_left hacc, ite_eq_left hacc]
      · rw [ite_eq_right hacc, ite_eq_right hacc]
    · simp [Finset.sum_const, Finset.card_univ]

end S3Fam

/-- **The bound at q = 0.104 with per-type levels, certified under a sequential design with per-type sample sizes**:
for looks `J`, sample sizes `n t j` and cutoffs `k t j` per type and look, and `F(k t j; n t j, level t) ≤ α` (level
`3.29e-4` for the bulk type, `9.87e-4` for the six edge types), under the binomial model of the counts at each look
with the true reference rates at q = 0.104, either the conclusion of `theoremB_q104_TE` holds, or the design (every
type accepted at some look) accepts with probability at most `|J| α`. -/
theorem theoremB_certified_q104_TE_seqN (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n t j)
    (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n t j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ α) :
    TheoremQ104TEConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ Fintype.card J * α :=
  (sp.toFam hV6).certified_seqKCol_iutN 2 (q := 0.104) (κe := 3) (εb := 3.29e-4) (by norm_num) (by norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num) (C := TheoremQ104TEConcl sp.L)
    (fun hstat _q hq _W _H hW hH => theoremB_q104_TE sp hV6 hD hL2 hcov hstat hq hW hH) P hP n k hk Kc hlaw hcp

/-- **The threshold at q = 0.104 with per-type levels, certified under a sequential design with per-type sample
sizes**: with the hypotheses of `theoremB_certified_q104_TE_seqN`, either `ThresholdConclQ104TE L` holds or the design
accepts with probability at most `|J| α`. -/
theorem threshold_q104_TE_general_certified_seqN (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n t j)
    (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n t j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ α) :
    ThresholdConclQ104TE sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ Fintype.card J * α :=
  (theoremB_certified_q104_TE_seqN sp hV6 hD hL2 hcov P hP n k hk Kc hlaw hcp).imp
    (thresholdConclQ104TE_of_theoremQ104TEConcl (by omega)) id

end QECML
