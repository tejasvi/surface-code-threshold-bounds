import QECML.CPConfidence

/-!
# The q = 0.102 certificate: acceptance arithmetic and confidence, seven types

Registered parameters: acceptance threshold `ε* = 3e-4`, `n = 200000`
samples per type, accept iff every one of the seven types has at most `k = 17` bad blocks, per-type level
`α / 7 = 10⁻⁹ / 7` (Bonferroni over the seven types: `α = 10⁻⁹`).

* `cp_accept_q102`, `cp_reject_q102`: `F(17; 2·10⁵, 3e-4) ≤ 10⁻⁹ / 7 < F(18; 2·10⁵, 3e-4)`. Since `F(k; n, ·)` is
  antitone on `[0, 1]` (`binomCDF_antitoneOn`), the first says that the exact one-sided Clopper–Pearson upper bound at
  level `10⁻⁹ / 7` after `17` bad blocks is at most `ε*`, and the second that it exceeds `ε*` after `18`. Both are
  `decide +kernel` evaluations of closed Boolean checks (`cpCheck`, `cpCheckGt`) plus their soundness lemmas; no
  `native_decide`.
* `cert_confidence_q102`: under the binomial model of the counts (`hlaw`), whatever the true rates, the probability of
  accepting while some true rate exceeds `ε*` is at most `7 · 10⁻⁹ / 7 = 10⁻⁹`.
-/

namespace QECML

/-- `F(17; 2·10⁵, 3e-4) ≤ 10⁻⁹ / 7`. -/
theorem cp_accept_q102 : binomCDF 200000 17 3e-4 ≤ 1e-9 / 7 := by
  have h := cpCheck_sound (n := 200000) (k := 17) (a := 3) (b := 10000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- One step above the cutoff: `10⁻⁹ / 7 < F(18; 2·10⁵, 3e-4)`. -/
theorem cp_reject_q102 : 1e-9 / 7 < binomCDF 200000 18 3e-4 := by
  have h := cpCheckGt_sound (n := 200000) (k := 18) (a := 3) (b := 10000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- **Confidence of the q = 0.102 certificate** (`n = 2·10⁵` per type, accept iff every one of the seven types has at
most 17 bad blocks, `ε* = 3e-4`, level `10⁻⁹ / 7` per type): under the binomial model `hlaw`, whatever the true rates
`ε t`, the probability of accepting while some true rate exceeds `ε*` is at most `10⁻⁹`. -/
theorem cert_confidence_q102 {Ω T : Type*} [Fintype Ω] [Fintype T] (hT : Fintype.card T = 7) (P : Ω → ℝ)
    (hP : ∀ ω, 0 ≤ P ω) (K : T → Ω → ℕ) (ε : T → ℝ) (hε : ∀ t, ε t ≤ 1)
    (hlaw : ∀ t j, (∑ ω, if K t ω = j then P ω else 0) =
      ((Nat.choose 200000 j : ℕ) : ℝ) * ε t ^ j * (1 - ε t) ^ (200000 - j)) :
    (∑ ω, if (∀ t, K t ω ≤ 17) ∧ (∃ t, 3e-4 < ε t) then P ω else 0) ≤ 1e-9 := by
  have h := cp_confidence P hP (n := 200000) (k := 17) (by norm_num) K ε hε hlaw (εhat := 3e-4)
    (α := 1e-9 / 7) (by norm_num) (by norm_num) cp_accept_q102
  rw [hT] at h
  refine (accept_bad_le P hP K ε 17 3e-4).trans (h.trans ?_)
  norm_num

end QECML
