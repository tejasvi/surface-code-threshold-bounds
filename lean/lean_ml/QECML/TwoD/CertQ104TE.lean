import QECML.TwoD.T2ColH2D
import QECML.S3.CertSeqK

/-!
# The bound at q = 0.104 with per-type levels, certified under a sequential design

`theoremB_q104_TE` assumes `HstatKCol 2 0.104 3 3.29e-4`: the bulk reference block is bad with probability at most
`3.29e-4` and each of the six edge reference blocks at most `3 · 3.29e-4`. A sequential design may then test each type
against its own level, with its own cutoffs.

* `cert_confidence_seq_iut_typed` (intersection–union with per-type levels and cutoffs): if the count of type `t0` at
  look `j` is Binomial(`n j`, `ε t0`) (marginals only), `F(k t0 j; n j, εs t0) ≤ α j` at every look and the true rate
  `ε t0` exceeds the level `εs t0`, the probability of accepting every type at some look is at most `Σ_j α j`.
* `S3Fam.levelKCol`, `S3Fam.certified_seqKCol_iut`: a conclusion that follows from `HstatKCol K q κe εb` holds, or the
  design that accepts every type at some look accepts with probability at most `|J| α`, when
  `F(k t j; n j, level t) ≤ α` for every type and look.
* `TheoremQ104TEConcl`, `theoremB_certified_q104_TE_seq`: the conclusion of `theoremB_q104_TE`, certified under a
  sequential design. The looks, sample sizes, cutoffs and level are parameters, which a registered design fixes.
-/

open Finset Classical

namespace QECML

/-- **Intersection–union with per-type levels and cutoffs**: if the count `K t j` of type `t` at look `j` is
Binomial(`n j`, `ε t`) (`hlaw`, marginals only), `F(k t0 j; n j, εs t0) ≤ α j` at every look and the type `t0` has true
rate above its level `εs t0`, then the probability of accepting every type at some look is at most `Σ_j α j`. -/
theorem cert_confidence_seq_iut_typed {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : J → ℕ) (k : T → J → ℕ) (hk : ∀ t j, k t j < n j) (K : T → J → Ω → ℕ)
    (ε : T → ℝ) (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n j - m))
    (εs : T → ℝ) (hεs0 : ∀ t, 0 ≤ εs t) (hεs1 : ∀ t, εs t ≤ 1) (α : J → ℝ)
    (hcp : ∀ t j, binomCDF (n j) (k t j) (εs t) ≤ α j) {t0 : T} (ht0 : εs t0 < ε t0) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k t j) then P ω else 0) ≤ ∑ j, α j := by
  have h := cp_confidence_gen (I := J) P hP n (k t0) (hk t0) (fun j => K t0 j) (fun _ => ε t0) (fun _ => hε t0)
    (fun j m => hlaw t0 j m) (hεs0 t0) (hεs1 t0) α (hcp t0)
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

/-- The level of type `t` in `HstatKCol K q κe εb`: `εb` for the bulk type `K + 1`, `κe εb` for the edge types. -/
def levelKCol (K : ℕ) (κe εb : ℝ) (t : Fin (2 * K + 3)) : ℝ :=
  if t.val = K + 1 then εb else κe * εb

/-- **Certified conclusion with per-type levels, intersection–union form**: a conclusion `C` that follows from
`HstatKCol K q κe εb` holds, or the design that accepts every type at some look accepts with probability at most
`|J| α`, when `F(k t j; n j, level t) ≤ α` for every type and look. If `C` fails, some type has a true reference rate
above its level, and the design accepts only if that type is accepted at some look. -/
theorem certified_seqKCol_iut (K : ℕ) {q κe εb : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hl0 : ∀ t, 0 ≤ levelKCol K κe εb t) (hl1 : ∀ t, levelKCol K κe εb t ≤ 1)
    {C : Prop} (hC : fam.HstatKCol K q κe εb → C) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : J → ℕ) (k : Fin (2 * K + 3) → J → ℕ) (hk : ∀ t j, k t j < n j)
    (Kc : Fin (2 * K + 3) → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * fam.refRateK K q t ^ m * (1 - fam.refRateK K q t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n j) (k t j) (levelKCol K κe εb t) ≤ α) :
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
    have h := cert_confidence_seq_iut_typed P hP n k hk Kc (fam.refRateK K q)
      (fun t => fam.refRateK_le_one K hq0 hq1 t) hlaw (levelKCol K κe εb) hl0 hl1 (fun _ => α) hcp ht0
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) (h.trans (le_of_eq ?_))
    · by_cases hacc : ∀ t, ∃ j, Kc t j ω ≤ k t j
      · rw [ite_eq_left hacc, ite_eq_left hacc]
      · rw [ite_eq_right hacc, ite_eq_right hacc]
    · simp [Finset.sum_const, Finset.card_univ]

end S3Fam

/-- The conclusion of `theoremB_q104_TE` for a block side `L`. -/
def TheoremQ104TEConcl (L : ℕ) : Prop :=
  ∀ (q : ℝ), q ≤ 0.104 → ∀ (W H : ℕ), 1 ≤ W → 41 * L ≤ H →
    pMLPlanar (W - 1) (H - 1) q ≤
      40 * (nxOfN 6 L W : ℝ) * Real.exp (-0.1 * ((nyOf L H : ℝ) - 40)) +
        4.09e4 * (nxOfN 6 L W : ℝ) * Real.exp (-0.015 * ((nyOf L H : ℝ) - 40))

/-- **The bound at q = 0.104 with per-type levels, certified under a sequential design**: for looks `J` with sample
sizes `n j`, per-type cutoffs `k t j` and `F(k t j; n j, level t) ≤ α` (level `3.29e-4` for the bulk type, `9.87e-4`
for the six edge types), under the binomial model of the counts at each look with the true reference rates at
q = 0.104, either the conclusion of `theoremB_q104_TE` holds, or the design (every type accepted at some look) accepts
with probability at most `|J| α` (`certified_seqKCol_iut`). -/
theorem theoremB_certified_q104_TE_seq (sp : S3Prog) (hV6 : sp.V6) (hD : 4 + 2 * sp.R / sp.L = 6)
    (hL2 : 2 ≤ sp.L) (hcov : (sp.toFam hV6).Hcov) {Ω J : Type*} [Fintype Ω] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n : J → ℕ) (k : Fin 7 → J → ℕ) (hk : ∀ t j, k t j < n j) (Kc : Fin 7 → J → Ω → ℕ)
    (hlaw : ∀ t j m, (∑ ω, if Kc t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * (sp.toFam hV6).refRateK 2 0.104 t ^ m *
        (1 - (sp.toFam hV6).refRateK 2 0.104 t) ^ (n j - m))
    {α : ℝ} (hcp : ∀ t j, binomCDF (n j) (k t j) (S3Fam.levelKCol 2 3 3.29e-4 t) ≤ α) :
    TheoremQ104TEConcl sp.L ∨ (∑ ω, if (∀ t, ∃ j, Kc t j ω ≤ k t j) then P ω else 0) ≤ Fintype.card J * α :=
  (sp.toFam hV6).certified_seqKCol_iut 2 (q := 0.104) (κe := 3) (εb := 3.29e-4) (by norm_num) (by norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num)
    (fun t => by unfold S3Fam.levelKCol; split_ifs <;> norm_num) (C := TheoremQ104TEConcl sp.L)
    (fun hstat _q hq _W _H hW hH => theoremB_q104_TE sp hV6 hD hL2 hcov hstat hq hW hH) P hP n k hk Kc hlaw hcp

end QECML
