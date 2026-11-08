import QECML.ClopperPearson

/-!
# The q = 0.103 certificate: Clopper–Pearson arithmetic of the registered looks

The registered looks: sample sizes 125,040 / 187,560 / 250,080 per type
(`n_max = 250,080`), cutoffs 7 / 19 / 32, acceptance threshold `ε* = 3.29e-4`, level
`10⁻⁹ / 3` per look (each type is tested at the full `α = 10⁻⁹`, split over its three looks; intersection–union over
the seven types).

For each look `j`, `cp_accept_q103_j*` is `F(c_j; n_j, ε*) ≤ 10⁻⁹ / 3` and `cp_reject_q103_j*` is
`10⁻⁹ / 3 < F(c_j + 1; n_j, ε*)`: `c_j` is the largest count accepted at that look. All are `decide +kernel`
evaluations of closed Boolean checks (`cpCheck`, `cpCheckGt`) plus their soundness lemmas; no `native_decide`.
-/

namespace QECML

/-- Look 1: `F(7; 125,040, 3.29e-4) ≤ 10⁻⁹ / 3`. -/
theorem cp_accept_q103_j1 : binomCDF 125040 7 3.29e-4 ≤ 1e-9 / 3 := by
  have h := cpCheck_sound (n := 125040) (k := 7) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Look 1, one step above the cutoff: `10⁻⁹ / 3 < F(8; 125,040, 3.29e-4)`. -/
theorem cp_reject_q103_j1 : 1e-9 / 3 < binomCDF 125040 8 3.29e-4 := by
  have h := cpCheckGt_sound (n := 125040) (k := 8) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Look 2: `F(19; 187,560, 3.29e-4) ≤ 10⁻⁹ / 3`. -/
theorem cp_accept_q103_j2 : binomCDF 187560 19 3.29e-4 ≤ 1e-9 / 3 := by
  have h := cpCheck_sound (n := 187560) (k := 19) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Look 2, one step above the cutoff: `10⁻⁹ / 3 < F(20; 187,560, 3.29e-4)`. -/
theorem cp_reject_q103_j2 : 1e-9 / 3 < binomCDF 187560 20 3.29e-4 := by
  have h := cpCheckGt_sound (n := 187560) (k := 20) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Look 3: `F(32; 250,080, 3.29e-4) ≤ 10⁻⁹ / 3`. -/
theorem cp_accept_q103_j3 : binomCDF 250080 32 3.29e-4 ≤ 1e-9 / 3 := by
  have h := cpCheck_sound (n := 250080) (k := 32) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Look 3, one step above the cutoff: `10⁻⁹ / 3 < F(33; 250,080, 3.29e-4)`. -/
theorem cp_reject_q103_j3 : 1e-9 / 3 < binomCDF 250080 33 3.29e-4 := by
  have h := cpCheckGt_sound (n := 250080) (k := 33) (a := 329) (b := 1000000) (c := 1) (d := 3000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  norm_num at h ⊢
  exact h

end QECML
