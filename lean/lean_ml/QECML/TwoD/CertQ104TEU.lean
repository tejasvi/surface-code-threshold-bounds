import QECML.TwoD.CertQ104TEN

/-!
# The q = 0.104 certified statements in the per-type union form

The registration states the confidence of the certificate in the per-type union form: each type `t` is
tested at its own looks, and its false-acceptance probability is at most `Σ_j F(c_j; n_j, ε*_t) ≤ 10⁻⁹`
(intersection–union over the seven types, no split over the types). This module states the certified results in that
form, with sample sizes and cutoffs per type and look.

* `cert_confidence_seq_iut_union`: if the count `K t j` of type `t` at look `j` is Binomial(`n t j`, `ε t`) (marginals
  only), every type's sum `Σ_j F(k t j; n t j, εs t)` is at most `β`, and the type `t0` has true rate above its level
  `εs t0`, then the probability of accepting every type at some look is at most `β`.
* `S3Fam.certified_seqKCol_iut_union`: a conclusion that follows from `HstatKCol K q κe εb` holds, or the design
  accepts with probability at most `β`, when `Σ_j F(k t j; n t j, level t) ≤ β` for every type.
* `theoremB_certified_q104_TE_useq`, `threshold_q104_TE_general_certified_useq`: the conclusions `TheoremQ104TEConcl`
  and `ThresholdConclQ104TE`, certified in the union form under a sequential design with per-type sample sizes.
-/

open Finset Classical

namespace QECML

/-- **Intersection–union, per-type union form**: if the count `K t j` of type `t` at look `j` is
Binomial(`n t j`, `ε t`) (`hlaw`, marginals only), every type's sum over its looks `Σ_j F(k t j; n t j, εs t)` is at
most `β` and the type `t0` has true rate above its level `εs t0`, then the probability of accepting every type at some
look is at most `β`. -/
theorem cert_confidence_seq_iut_union {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : T → J → ℕ) (k : T → J → ℕ) (hk : ∀ t j, k t j < n t j) (K : T → J → Ω → ℕ)
    (ε : T → ℝ) (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n t j - m))
    (εs : T → ℝ) (hεs0 : ∀ t, 0 ≤ εs t) (hεs1 : ∀ t, εs t ≤ 1) {β : ℝ}
    (hU : ∀ t, ∑ j, binomCDF (n t j) (k t j) (εs t) ≤ β) {t0 : T} (ht0 : εs t0 < ε t0) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k t j) then P ω else 0) ≤ β := by
  have h := cp_confidence_gen (I := J) P hP (n t0) (k t0) (hk t0) (fun j => K t0 j) (fun _ => ε t0)
    (fun _ => hε t0) (fun j m => hlaw t0 j m) (hεs0 t0) (hεs1 t0)
    (fun j => binomCDF (n t0 j) (k t0 j) (εs t0)) (fun _ => le_rfl)
  refine le_trans (le_trans (Finset.sum_le_sum fun ω _ => ?_) h) (hU t0)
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

/-- **Certified conclusion with per-type levels and sample sizes, union form**: a conclusion `C` that follows from
`HstatKCol K q κe εb` holds, or the design that accepts every type at some look accepts with probability at most `β`,
when every type's sum over its looks `Σ_j F(k t j; n t j, level t)` is at most `β`. -/
theorem certified_seqKCol_iut_union (K : ℕ) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl0 : ∀ t, 0 ≤ levelKCol K κe εb t) (hl1 : ∀ t, levelKCol K κe εb t ≤ 1)
    {C : Prop} (hC : fam.HstatKCol K q κe εb → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin (2 * K + 3) → J → ℕ) (k : Fin (2 * K + 3) → J → ℕ)
    (hk : ∀ t j, k t j < n t j) (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, binomCDF (n t j) (k t j) (levelKCol K κe εb t) ≤ β) :
    C ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ β := by
  by_cases hstat : fam.HstatKCol K q κe εb
  · exact Or.inl (hC hstat)
  · refine Or.inr ?_
    have hex : ∃ t, levelKCol K κe εb t < fam.refRateK K q t := by
      unfold S3Fam.HstatKCol at hstat
      push Not at hstat
      obtain ⟨t, ht⟩ := hstat
      exact ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    have h := cert_confidence_seq_iut_union P hP n k hk Kc (fam.refRateK K q)
      (fun t => fam.refRateK_le_one K hq0 hq1 t) hlaw (levelKCol K κe εb) hl0 hl1 hU ht0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, ∃ j, Kc t j ω ≤ k t j
    · rw [ite_eq_left hacc, ite_eq_left hacc]
    · rw [ite_eq_right hacc, ite_eq_right hacc]

end S3Fam

/-- **The bound at q = 0.104 with per-type levels, certified in the union form**: for looks `J`, sample sizes `n t j`
and cutoffs `k t j` per type and look, and `Σ_j F(k t j; n t j, level t) ≤ β` for every type (level `3.29e-4` for the
bulk type, `9.87e-4` for the six edge types), under the binomial model of the counts at each look with the true
reference rates at q = 0.104, either the conclusion of `theoremB_q104_TE` holds, or the design (every type accepted at
some look) accepts with probability at most `β`. -/
theorem theoremB_certified_q104_TE_useq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n t j)
    (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ β) :
    TheoremQ104TEConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ β :=
  (sp.toFam hV6).certified_seqKCol_iut_union 2 (q := 0.104) (κe := 3) (εb := 3.29e-4) (by norm_num) (by norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num) (C := TheoremQ104TEConcl sp.L)
    (fun hstat _q hq _W _H hW hH => theoremB_q104_TE sp hV6 hD hL2 hcov hstat hq hW hH) P hP n k hk Kc hlaw hU

/-- **The threshold at q = 0.104 with per-type levels, certified in the union form**: with the hypotheses of
`theoremB_certified_q104_TE_useq`, either `ThresholdConclQ104TE L` holds or the design accepts with probability at
most `β`. -/
theorem threshold_q104_TE_general_certified_useq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n t j)
    (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ β) :
    ThresholdConclQ104TE sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ β :=
  (theoremB_certified_q104_TE_useq sp hV6 hD hL2 hcov P hP n k hk Kc hlaw hU).imp
    (thresholdConclQ104TE_of_theoremQ104TEConcl (by omega)) id

end QECML
