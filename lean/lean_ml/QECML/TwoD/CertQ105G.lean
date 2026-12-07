import QECML.CPSeq
import QECML.TwoD.CertQ104TE
import QECML.TwoD.STQ105m

/-!
# The q = 0.105 certificate (κ_e = 4.8): the union form with inactive looks

A sequential design may have looks at which a type can never be accepted (registered cutoff `-1`, for instance at the
first look of a type whose sample size there is too small for its level). This module states the certified results in
the registered per-type union form with an activity flag per type and look: a type is accepted at look `j` only if
the look is active for it and its count is at most the cutoff, and only the active looks enter the union sum.

* `cert_confidence_seq_iut_union_act`: if the count `K t j` of type `t` at look `j` is Binomial(`n t j`, `ε t`)
  (marginals only), every type's sum `Σ_{j active} F(k t j; n t j, εs t)` is at most `β`, and the type `t0` has true
  rate above its level `εs t0`, then the probability of accepting every type at some active look is at most `β`.
* `S3Fam.certified_seqKCol_iut_union_act`: a conclusion that follows from `HstatKCol K q κe εb` holds, or the design
  accepts with probability at most `β`, when every type's active sum is at most `β`.
* `TheoremQ105M3cConcl`, `ThresholdQ105M3cConcl`: the conclusions of `theoremB_q105_M3c` and `threshold_q105_M3c`.
* `theoremB_certified_q105_M3c_useq`, `threshold_q105_M3c_certified_useq`: these conclusions, certified in the union
  form with activity flags, at the levels `S3Fam.levelKCol 2 4.8 3.62e-4` (`3.62e-4` for the bulk type, `4.8 · 3.62e-4`
  for the six edge types).
-/

open Finset Classical Filter Topology

namespace QECML

/-- **Intersection–union, union form, with inactive looks**: if the count `K t j` of type `t` at look `j` is
Binomial(`n t j`, `ε t`) (`hlaw`, marginals only), every type's sum over its active looks `Σ_{j : act t j} F(k t j;
n t j, εs t)` is at most `β`, and the type `t0` has true rate above its level `εs t0`, then the probability of
accepting every type at some active look is at most `β`. -/
theorem cert_confidence_seq_iut_union_act {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : T → J → ℕ) (k : T → J → ℕ) (act : T → J → Bool) (hk : ∀ t j, k t j < n t j)
    (K : T → J → Ω → ℕ) (ε : T → ℝ) (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n t j - m))
    (εs : T → ℝ) (hεs0 : ∀ t, 0 ≤ εs t) (hεs1 : ∀ t, εs t ≤ 1) {β : ℝ}
    (hU : ∀ t, ∑ j, (if act t j = true then binomCDF (n t j) (k t j) (εs t) else 0) ≤ β) {t0 : T}
    (ht0 : εs t0 < ε t0) :
    (∑ ω, if (∀ t, ∃ j, act t j = true ∧ K t j ω ≤ k t j) then P ω else 0) ≤ β := by
  have h := cp_confidence_gen (I := {j : J // act t0 j = true}) P hP (fun i => n t0 i.1) (fun i => k t0 i.1)
    (fun i => hk t0 i.1) (fun i => K t0 i.1) (fun _ => ε t0) (fun _ => hε t0) (fun i m => hlaw t0 i.1 m)
    (hεs0 t0) (hεs1 t0) (fun i => binomCDF (n t0 i.1) (k t0 i.1) (εs t0)) (fun _ => le_rfl)
  have hsum : (∑ i : {j : J // act t0 j = true}, binomCDF (n t0 i.1) (k t0 i.1) (εs t0)) =
      ∑ j, (if act t0 j = true then binomCDF (n t0 j) (k t0 j) (εs t0) else 0) := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (univ.filter fun j => act t0 j = true) (fun j => by simp)
      (fun j => binomCDF (n t0 j) (k t0 j) (εs t0))).symm
  refine le_trans (le_trans (Finset.sum_le_sum fun ω _ => ?_) h) (hsum.trans_le (hU t0))
  by_cases hacc : ∀ t, ∃ j, act t j = true ∧ K t j ω ≤ k t j
  · obtain ⟨j, hj1, hj2⟩ := hacc t0
    have h2 : ∃ i : {j : J // act t0 j = true}, εs t0 < ε t0 ∧ K t0 i.1 ω ≤ k t0 i.1 := ⟨⟨j, hj1⟩, ht0, hj2⟩
    rw [ite_eq_left hacc, ite_eq_left h2]
  · rw [ite_eq_right hacc]
    split_ifs
    · exact hP ω
    · exact le_rfl

namespace S3Fam

variable (fam : S3Fam)

/-- **Certified conclusion with per-type levels and sample sizes, union form, inactive looks**: a conclusion `C` that
follows from `HstatKCol K q κe εb` holds, or the design that accepts every type at some active look accepts with
probability at most `β`, when every type's sum over its active looks `Σ_j F(k t j; n t j, level t)` is at most `β`. -/
theorem certified_seqKCol_iut_union_act (K : ℕ) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl0 : ∀ t, 0 ≤ levelKCol K κe εb t) (hl1 : ∀ t, levelKCol K κe εb t ≤ 1)
    {C : Prop} (hC : fam.HstatKCol K q κe εb → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin (2 * K + 3) → J → ℕ) (k : Fin (2 * K + 3) → J → ℕ)
    (act : Fin (2 * K + 3) → J → Bool) (hk : ∀ t j, k t j < n t j) (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, (if act t j = true then binomCDF (n t j) (k t j) (levelKCol K κe εb t) else 0) ≤ β) :
    C ∨ (∑ ω, if (∀ t, ∃ j, act t j = true ∧ Kc t j ω ≤ k t j) then P ω else 0) ≤ β := by
  by_cases hstat : fam.HstatKCol K q κe εb
  · exact Or.inl (hC hstat)
  · refine Or.inr ?_
    have hex : ∃ t, levelKCol K κe εb t < fam.refRateK K q t := by
      unfold S3Fam.HstatKCol at hstat
      push Not at hstat
      obtain ⟨t, ht⟩ := hstat
      exact ⟨t, ht⟩
    obtain ⟨t0, ht0⟩ := hex
    have h := cert_confidence_seq_iut_union_act P hP n k act hk Kc (fam.refRateK K q)
      (fun t => fam.refRateK_le_one K hq0 hq1 t) hlaw (levelKCol K κe εb) hl0 hl1 hU ht0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
    by_cases hacc : ∀ t, ∃ j, act t j = true ∧ Kc t j ω ≤ k t j
    · rw [ite_eq_left hacc, ite_eq_left hacc]
    · rw [ite_eq_right hacc, ite_eq_right hacc]

end S3Fam

/-- The conclusion of `theoremB_q105_M3c` for a block side `L`. -/
def TheoremQ105M3cConcl (L : ℕ) : Prop :=
  ∀ (q : ℝ), q ≤ 0.105 → ∀ (W H : ℕ), 1 ≤ W → 41 * L ≤ H →
    pMLPlanar (W - 1) (H - 1) q ≤
      59 * (nxOfN 6 L W : ℝ) * Real.exp (-0.1 * ((nyOf L H : ℝ) - 40)) +
        1.34e5 * (nxOfN 6 L W : ℝ) * Real.exp (-0.015 * ((nyOf L H : ℝ) - 40))

/-- The conclusion of `threshold_q105_M3c`: for every `q ∈ [0, 0.105]` the ML failure probability along square codes
tends to `0`. -/
def ThresholdQ105M3cConcl : Prop :=
  ∀ (q : ℝ), 0 ≤ q → q ≤ 0.105 → Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0)

/-- **The bound at q = 0.105 (κ_e = 4.8), certified in the union form with inactive looks**: for looks `J`, sample sizes
`n t j`, cutoffs `k t j` and activity flags `act t j` per type and look, and `Σ_{j active} F(k t j; n t j, level t) ≤ β`
for every type (level `3.62e-4` for the bulk type, `4.8 · 3.62e-4` for the six edge types), under the binomial model of
the counts at each look with the true reference rates at q = 0.105, either the conclusion of `theoremB_q105_M3c` holds,
or the design (every type accepted at some active look) accepts with probability at most `β`. -/
theorem theoremB_certified_q105_M3c_useq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (act : Fin 7 → J → Bool)
    (hk : ∀ t j, k t j < n t j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, (if act t j = true then binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 4.8 3.62e-4 t)
      else 0) ≤ β) :
    TheoremQ105M3cConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, act t j = true ∧ Kc t j ω ≤ k t j) then P ω else 0) ≤ β :=
  (sp.toFam hV6).certified_seqKCol_iut_union_act 2 (q := 0.105) (κe := 4.8) (εb := 3.62e-4) (by norm_num)
    (by norm_num) (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num) (C := TheoremQ105M3cConcl sp.L)
    (fun hstat _q hq _W _H hW hH => theoremB_q105_M3c sp hV6 hD hL2 hcov hstat hq hW hH) P hP n k act hk Kc hlaw hU

/-- **The threshold at q = 0.105 (κ_e = 4.8), certified in the union form with inactive looks**: with the hypotheses of
`theoremB_certified_q105_M3c_useq`, either `ThresholdQ105M3cConcl` holds or the design accepts with probability at
most `β`. -/
theorem threshold_q105_M3c_certified_useq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : Fin 7 → J → ℕ) (k : Fin 7 → J → ℕ) (act : Fin 7 → J → Bool)
    (hk : ∀ t j, k t j < n t j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n t j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.105 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.105 t) ^ (n t j - m))
    {β : ℝ} (hU : ∀ t, ∑ j, (if act t j = true then binomCDF (n t j) (k t j) (S3Fam.levelKCol 2 4.8 3.62e-4 t)
      else 0) ≤ β) :
    ThresholdQ105M3cConcl ∨ (∑ ω, if (∀ t, ∃ j, act t j = true ∧ Kc t j ω ≤ k t j) then P ω else 0) ≤ β :=
  (sp.toFam hV6).certified_seqKCol_iut_union_act 2 (q := 0.105) (κe := 4.8) (εb := 3.62e-4) (by norm_num)
    (by norm_num) (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num) (C := ThresholdQ105M3cConcl)
    (fun hstat _q hq0 hq => threshold_q105_M3c sp hV6 hD hL2 hcov hstat hq0 hq) P hP n k act hk Kc hlaw hU

end QECML
