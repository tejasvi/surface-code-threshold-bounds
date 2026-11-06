import QECML.TwoD.CertObserved
import QECML.TwoD.HeadlineQ102

/-!
# The accepted q = 0.102 certificate: the observed counts satisfy the registered acceptance rule

The registered experiment (L = 280, R = 419, n = 200000 samples per type, accept iff every type has at most 17 bad
blocks) accepted, with the bad-block counts bulk 11, L0 8, L1 6, L2 13, R0 3, R1 13, R2 12. In the indexing of the
reference blocks (`refRateQ102`: column `t` of the `7 × 7`-block reference code, 0 = L0, 1 = L1, 2 = L2, 3 = bulk,
4 = R2, 5 = R1, 6 = R0, as registered) the counts are `obsKQ102 = ![8, 6, 13, 11, 12, 13, 3]`, each out of
`obsNQ102 t = 200000`.

* `obs_accept_q102`: the observed pairs satisfy the registered acceptance rule (`n = 200000`, `k ≤ 17`), so the
  observed outcome lies in the acceptance event `∀ t, K t ≤ 17` of `theoremB_certified_q102` and
  `threshold_q102_general_certified` (kernel evaluation).
* `obs_cp_q102`: for every type, `F(k_t; 2·10⁵, 3e-4) ≤ 10⁻⁹ / 7`: the exact one-sided Clopper–Pearson upper bound at
  level `10⁻⁹ / 7` is at most `ε* = 3e-4`, from `cp_accept_q102` (the rule's tail at the cutoff) and the monotonicity
  of the lower tail in `k`.
-/

open Finset

namespace QECML

/-- The observed bad-block counts of the accepted q = 0.102 certificate, indexed by reference column
(`L0, L1, L2, bulk, R2, R1, R0`). -/
def obsKQ102 : Fin 7 → ℕ := ![8, 6, 13, 11, 12, 13, 3]

/-- The observed numbers of samples per type. -/
def obsNQ102 : Fin 7 → ℕ := fun _ => 200000

/-- The registered acceptance rule for one type: `n = 200000` samples and at most `17` bad blocks. -/
def accQ102 (n k : ℕ) : Bool := n == 200000 && decide (k ≤ 17)

/-- **The observed pairs satisfy the acceptance rule.** -/
theorem obs_accept_q102 : ∀ t, accQ102 (obsNQ102 t) (obsKQ102 t) = true := by decide

/-- The observed outcome lies in the acceptance event of `theoremB_certified_q102`. -/
theorem obsKQ102_le : ∀ t, obsKQ102 t ≤ 17 := by decide

/-- **Each type's Clopper–Pearson condition**: `F(k_t; 2·10⁵, 3e-4) ≤ 10⁻⁹ / 7`. -/
theorem obs_cp_q102 : ∀ t, binomCDF 200000 (obsKQ102 t) 3e-4 ≤ 1e-9 / 7 := fun t =>
  (binomCDF_mono_k (obsKQ102_le t) (by norm_num) (by norm_num)).trans cp_accept_q102

/-! ## The quoted Clopper–Pearson upper bounds

For the observed `k = 3, 6, 8, 11, 12, 13` the exact one-sided upper bound `p_U` at level `10⁻⁹ / 7` (the root of
`F(k; 2·10⁵, p) = 10⁻⁹ / 7`) is quoted rounded up to four digits: `1.566e-4, 1.905e-4, 2.111e-4, 2.400e-4, 2.493e-4,
2.585e-4`. Since `F(k; n, ·)` is antitone on `[0, 1]`, `F(k; n, u) ≤ 10⁻⁹ / 7` gives `p_U ≤ u`, and
`10⁻⁹ / 7 < F(k; n, u - 10⁻⁷)` gives `p_U > u - 10⁻⁷`: the quoted values are the correctly rounded-up bounds. The
largest, `ε̂ = 2.585e-4` at `k = 13` (types L2 and R1), is the rate of the registration's sharper constants (a remark,
numerics outside Lean). Kernel evaluations (`decide +kernel`). -/

theorem cp_upper_q102_k3 : binomCDF 200000 3 (1566 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 3) (a := 1566) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_upper_q102_k6 : binomCDF 200000 6 (1905 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 6) (a := 1905) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_upper_q102_k8 : binomCDF 200000 8 (2111 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 8) (a := 2111) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_upper_q102_k11 : binomCDF 200000 11 (2400 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 11) (a := 2400) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_upper_q102_k12 : binomCDF 200000 12 (2493 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 12) (a := 2493) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_upper_q102_k13 : binomCDF 200000 13 (2585 / 10000000) ≤ 1 / 7000000000 := by
  have h := cpCheck_sound (n := 200000) (k := 13) (a := 2585) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k3 : 1 / 7000000000 < binomCDF 200000 3 (1565 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 3) (a := 1565) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k6 : 1 / 7000000000 < binomCDF 200000 6 (1904 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 6) (a := 1904) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k8 : 1 / 7000000000 < binomCDF 200000 8 (2110 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 8) (a := 2110) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k11 : 1 / 7000000000 < binomCDF 200000 11 (2399 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 11) (a := 2399) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k12 : 1 / 7000000000 < binomCDF 200000 12 (2492 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 12) (a := 2492) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

theorem cp_tight_q102_k13 : 1 / 7000000000 < binomCDF 200000 13 (2584 / 10000000) := by
  have h := cpCheckGt_sound (n := 200000) (k := 13) (a := 2584) (b := 10000000) (c := 1) (d := 7000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at h ⊢
  exact h

end QECML
