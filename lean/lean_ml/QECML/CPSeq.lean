import QECML.CPConfidence

/-!
# Clopper–Pearson acceptance with several looks per type

A sequential design looks at each type `t` after `n j` samples, for the looks `j : J` (for example
`n_max · (1/2, 3/4, 1)`), and accepts the type at the first look `j` whose count is at most `k j`; the experiment
accepts when every type is accepted at some look. Only the marginal law of each count enters: the count `K t j` of
type `t` after `n j` samples is Binomial(`n j`, `ε t`), whatever the joint law of the counts of one type at its
different looks. The union bound then charges each pair (type, look) with its own level.

* `cp_confidence_gen`: Bonferroni over any finite index set, each index with its own sample size, cutoff and level
  (`cp_confidence` is the case of one sample size, one cutoff and one level).
* `accept_seq_bad_le`: accepting every type at some look while some true rate exceeds `ε*` is contained in the union
  over (type, look) of the events "true rate above `ε*` and count at most the cutoff".
* `cert_confidence_seq`, `cert_confidence_seq_unif`: under the binomial model of the counts at each look, the
  probability of accepting while some true rate exceeds `ε*` is at most `|T| Σ_j α_j`, where `F(k j; n j, ε*) ≤ α_j`;
  with one level `α` per look, at most `|T| |J| α` (for seven types and three looks at level `10⁻⁹ / 21`: `10⁻⁹`).
* `accept_all_le_one`, `cert_confidence_seq_iut`, `cert_confidence_seq_iut_unif` (intersection–union): accepting
  every type requires accepting each type, so when some type `t0` has a true rate above `ε*` the probability of
  accepting every type is at most that of accepting `t0` at some look, `Σ_j α_j` (one level `α` per look: `|J| α`;
  three looks at `10⁻⁹ / 3` give `10⁻⁹`). Every type may use the full level.

The sample sizes, cutoffs and levels are parameters here; a registered design supplies them, with the kernel checks
of `F(k j; n j, ε*) ≤ α_j` (`cpCheck_sound`).
-/

namespace QECML

/-- **Bonferroni with an index-dependent design**: on any finite probability space, if the count `K i` is
Binomial(`n i`, `ε i`) for every index `i` (hypothesis `hlaw`, marginals only) and `F(k i; n i, ε̂) ≤ α i`, then the
probability that some index has a true rate above `ε̂` and yet a count at most `k i` is at most `Σ_i α i`. -/
theorem cp_confidence_gen {Ω I : Type*} [Fintype Ω] [Fintype I] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (n k : I → ℕ) (hk : ∀ i, k i < n i) (K : I → Ω → ℕ) (ε : I → ℝ) (hε : ∀ i, ε i ≤ 1)
    (hlaw : ∀ i j, (∑ ω, if K i ω = j then P ω else 0) = ((n i).choose j : ℝ) * ε i ^ j * (1 - ε i) ^ (n i - j))
    {εhat : ℝ} (hεhat0 : 0 ≤ εhat) (hεhat1 : εhat ≤ 1) (α : I → ℝ)
    (hcp : ∀ i, binomCDF (n i) (k i) εhat ≤ α i) :
    (∑ ω, if ∃ i, εhat < ε i ∧ K i ω ≤ k i then P ω else 0) ≤ ∑ i, α i := by
  have hper : ∀ i, (∑ ω, if εhat < ε i ∧ K i ω ≤ k i then P ω else 0) ≤ α i := by
    intro i
    have hα : 0 ≤ α i := (binomCDF_nonneg hεhat0 hεhat1).trans (hcp i)
    by_cases ht : εhat < ε i
    · have hsum : (∑ ω, if εhat < ε i ∧ K i ω ≤ k i then P ω else 0) = binomCDF (n i) (k i) (ε i) := by
        simp only [ht, true_and]
        rw [binomCDF, ← Finset.sum_congr rfl fun j _ => hlaw i j, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [Finset.sum_ite_eq]
        simp [Finset.mem_range]
      rw [hsum]
      exact (binomCDF_antitoneOn (hk i) ⟨hεhat0, hεhat1⟩ ⟨by linarith, hε i⟩ ht.le).trans (hcp i)
    · simp only [ht, false_and, ↓reduceIte, Finset.sum_const_zero]
      exact hα
  calc (∑ ω, if ∃ i, εhat < ε i ∧ K i ω ≤ k i then P ω else 0)
      ≤ ∑ ω, ∑ i, if εhat < ε i ∧ K i ω ≤ k i then P ω else 0 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have hnn : ∀ i ∈ (Finset.univ : Finset I),
            0 ≤ (if εhat < ε i ∧ K i ω ≤ k i then P ω else 0) := fun i _ => by
          split_ifs
          · exact hP ω
          · exact le_rfl
        split_ifs with h
        · obtain ⟨i, hi⟩ := h
          have := Finset.single_le_sum hnn (Finset.mem_univ i)
          simpa [hi] using this
        · exact Finset.sum_nonneg hnn
    _ = ∑ i, ∑ ω, if εhat < ε i ∧ K i ω ≤ k i then P ω else 0 := Finset.sum_comm
    _ ≤ ∑ i, α i := Finset.sum_le_sum fun i _ => hper i

/-- Accepting every type at some look while some true rate exceeds `εs` is contained in the union over the pairs
(type, look) of "true rate above `εs` and count at most the look's cutoff". -/
theorem accept_seq_bad_le {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (K : T → J → Ω → ℕ) (k : J → ℕ) (ε : T → ℝ) (εs : ℝ) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) ∧ (∃ t, εs < ε t) then P ω else 0) ≤
      ∑ ω, if ∃ i : T × J, εs < ε i.1 ∧ K i.1 i.2 ω ≤ k i.2 then P ω else 0 := by
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    obtain ⟨hall, t, ht⟩ := h1
    obtain ⟨j, hj⟩ := hall t
    exact h2 ⟨(t, j), ht, hj⟩
  · exact hP ω
  · exact le_rfl

/-- **Confidence of a sequential design**: if the count `K t j` of type `t` at look `j` is Binomial(`n j`, `ε t`)
(`hlaw`, marginals only) and `F(k j; n j, ε*) ≤ α j` for every look, then, whatever the true rates, the probability of
accepting every type at some look while some true rate exceeds `ε*` is at most `|T| Σ_j α j`. -/
theorem cert_confidence_seq {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (K : T → J → Ω → ℕ) (ε : T → ℝ)
    (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n j - m))
    {εs : ℝ} (hεs0 : 0 ≤ εs) (hεs1 : εs ≤ 1) (α : J → ℝ) (hcp : ∀ j, binomCDF (n j) (k j) εs ≤ α j) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) ∧ (∃ t, εs < ε t) then P ω else 0) ≤
      Fintype.card T * ∑ j, α j := by
  refine (accept_seq_bad_le P hP K k ε εs).trans ?_
  have h := cp_confidence_gen (I := T × J) P hP (fun i => n i.2) (fun i => k i.2) (fun i => hk i.2)
    (fun i => K i.1 i.2) (fun i => ε i.1) (fun i => hε i.1) (fun i m => hlaw i.1 i.2 m) hεs0 hεs1
    (fun i => α i.2) (fun i => hcp i.2)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ]

/-- **Confidence of a sequential design, one level per look**: at most `|T| |J| α` when `F(k j; n j, ε*) ≤ α` for every
look (seven types, three looks and `α = 10⁻⁹ / 21` give `10⁻⁹`). -/
theorem cert_confidence_seq_unif {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (K : T → J → Ω → ℕ) (ε : T → ℝ)
    (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n j - m))
    {εs α : ℝ} (hεs0 : 0 ≤ εs) (hεs1 : εs ≤ 1) (hcp : ∀ j, binomCDF (n j) (k j) εs ≤ α) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) ∧ (∃ t, εs < ε t) then P ω else 0) ≤
      Fintype.card T * Fintype.card J * α := by
  refine (cert_confidence_seq P hP n k hk K ε hε hlaw hεs0 hεs1 (fun _ => α) hcp).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ, mul_assoc]

/-- **Acceptance of every type requires acceptance of each type** (intersection–union): the probability of accepting
every type at some look is at most the probability of accepting the type `t0` at some look. -/
theorem accept_all_le_one {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (K : T → J → Ω → ℕ) (k : J → ℕ) (t0 : T) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) then P ω else 0) ≤ ∑ ω, if (∃ j, K t0 j ω ≤ k j) then P ω else 0 := by
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1 t0) h2
  · exact hP ω
  · exact le_rfl

/-- **Confidence of a sequential design, intersection–union form**: if the count `K t j` of type `t` at look `j` is
Binomial(`n j`, `ε t`) (`hlaw`, marginals only), `F(k j; n j, ε*) ≤ α j` for every look and some type `t0` has true
rate above `ε*`, then the probability of accepting every type at some look is at most `Σ_j α j`: the looks of `t0`
alone carry the bound, so every type may use the full level. -/
theorem cert_confidence_seq_iut {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (K : T → J → Ω → ℕ) (ε : T → ℝ)
    (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n j - m))
    {εs : ℝ} (hεs0 : 0 ≤ εs) (hεs1 : εs ≤ 1) (α : J → ℝ) (hcp : ∀ j, binomCDF (n j) (k j) εs ≤ α j)
    {t0 : T} (ht0 : εs < ε t0) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) then P ω else 0) ≤ ∑ j, α j := by
  refine (accept_all_le_one P hP K k t0).trans ?_
  have h := cp_confidence_gen (I := J) P hP n k hk (fun j => K t0 j) (fun _ => ε t0) (fun _ => hε t0)
    (fun j m => hlaw t0 j m) hεs0 hεs1 α hcp
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h
  by_cases h1 : ∃ j, K t0 j ω ≤ k j
  · obtain ⟨j, hj⟩ := h1
    rw [ite_eq_left ⟨j, hj⟩, ite_eq_left ⟨j, ht0, hj⟩]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (by obtain ⟨j, -, hj⟩ := h2; exact ⟨j, hj⟩)]

/-- **Confidence of a sequential design, intersection–union form, one level per look**: at most `|J| α` when
`F(k j; n j, ε*) ≤ α` for every look and some true rate exceeds `ε*` (three looks at `α = 10⁻⁹ / 3` give `10⁻⁹`). -/
theorem cert_confidence_seq_iut_unif {Ω T J : Type*} [Fintype Ω] [Fintype T] [Fintype J] (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (n k : J → ℕ) (hk : ∀ j, k j < n j) (K : T → J → Ω → ℕ) (ε : T → ℝ)
    (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j m, (∑ ω, if K t j ω = m then P ω else 0) =
      ((n j).choose m : ℝ) * ε t ^ m * (1 - ε t) ^ (n j - m))
    {εs α : ℝ} (hεs0 : 0 ≤ εs) (hεs1 : εs ≤ 1) (hcp : ∀ j, binomCDF (n j) (k j) εs ≤ α)
    {t0 : T} (ht0 : εs < ε t0) :
    (∑ ω, if (∀ t, ∃ j, K t j ω ≤ k j) then P ω else 0) ≤ Fintype.card J * α := by
  refine (cert_confidence_seq_iut P hP n k hk K ε hε hlaw hεs0 hεs1 (fun _ => α) hcp ht0).trans (le_of_eq ?_)
  simp [Finset.sum_const, Finset.card_univ]

end QECML
