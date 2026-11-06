import QECML.Final
import QECML.S3.TypesK

/-!
# Square codes for `2K + 3` types: the ML failure probability tends to 0

`QECML.Final`'s square-code corollary with `n_x = max(n0, ⌈W/L⌉)` (`QECML.Final`: `n0 = 5`).

* `nxOfN_le`: `max(n0, ⌈H/L⌉) ≤ ⌊H/L⌋ + n0 + 1`.
* `evalN_tendsto_zero`: the bound at `(max(n0, ⌈H/L⌉), ⌊H/L⌋)` tends to `0` as `H → ∞`, for nonnegative prefactors
  and positive rates.
* `S3Fam.pML_square_tendsto_zeroK`: the 2D lemma, `HtypeK` and `HstatK` give, for every `q ∈ [0, q*]`, ML failure
  probabilities of the square planar codes of side `H` tending to `0`.
-/

open Filter Topology

namespace QECML

theorem nxOfN_le {L : ℕ} (hL : 1 ≤ L) (n0 H : ℕ) : nxOfN n0 L H ≤ nyOf L H + n0 + 1 := by
  have h1 := Nat.lt_div_mul_add (a := H) (b := L) (by omega)
  have h2 : (H + L - 1) / L < H / L + 2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega), add_mul]
    omega
  simp only [nxOfN, nyOf]
  generalize (H + L - 1) / L = b at h2 ⊢
  generalize H / L = a at h2 ⊢
  omega

/-- The bound at `(max(n0, ⌈H/L⌉), ⌊H/L⌋)` tends to `0` along square codes, for nonnegative prefactors and positive
rates. -/
theorem evalN_tendsto_zero (K : BoundConsts) (hC1 : 0 ≤ K.C1) (hC2 : 0 ≤ K.C2) (hs1 : 0 < K.s1)
    (hs2 : 0 < K.s2) (n0 : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    Tendsto (fun H : ℕ => K.eval (nxOfN n0 L H) (nyOf L H)) atTop (𝓝 0) := by
  have hny : Tendsto (fun H : ℕ => nyOf L H) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
  have t1 := ((tendsto_lin_mul_exp_neg ((n0 : ℝ) + 1) hs1).comp hny).const_mul (K.C1 * Real.exp (K.s1 * K.H0))
  have t2 := ((tendsto_lin_mul_exp_neg ((n0 : ℝ) + 1) hs2).comp hny).const_mul (K.C2 * Real.exp (K.s2 * K.H0))
  have hup := t1.add t2
  simp only [mul_zero, add_zero] at hup
  have key : ∀ (C s : ℝ) (H : ℕ), 0 ≤ C →
      C * (nxOfN n0 L H : ℝ) * Real.exp (-s * ((nyOf L H : ℝ) - K.H0)) ≤
        C * Real.exp (s * K.H0) * (((nyOf L H : ℕ) : ℝ) + ((n0 : ℝ) + 1)) *
          Real.exp (-(s * ((nyOf L H : ℕ) : ℝ))) := by
    intro C s H hC
    have he : Real.exp (-s * ((nyOf L H : ℝ) - K.H0)) =
        Real.exp (s * K.H0) * Real.exp (-(s * ((nyOf L H : ℕ) : ℝ))) := by
      rw [← Real.exp_add]
      ring_nf
    have hnx : (nxOfN n0 L H : ℝ) ≤ ((nyOf L H : ℕ) : ℝ) + ((n0 : ℝ) + 1) := by
      have := nxOfN_le hL n0 H
      have h' : ((nxOfN n0 L H : ℕ) : ℝ) ≤ ((nyOf L H + n0 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have e1 := Real.exp_pos (s * K.H0)
    have e2 := Real.exp_pos (-(s * ((nyOf L H : ℕ) : ℝ)))
    rw [he]
    calc C * (nxOfN n0 L H : ℝ) * (Real.exp (s * K.H0) * Real.exp (-(s * ((nyOf L H : ℕ) : ℝ))))
        = (C * Real.exp (s * K.H0)) * (nxOfN n0 L H : ℝ) * Real.exp (-(s * ((nyOf L H : ℕ) : ℝ))) := by ring
      _ ≤ (C * Real.exp (s * K.H0)) * (((nyOf L H : ℕ) : ℝ) + ((n0 : ℝ) + 1)) *
            Real.exp (-(s * ((nyOf L H : ℕ) : ℝ))) := by
          gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun H => ?_) (Eventually.of_forall fun H => ?_)
  · simp only [BoundConsts.eval]
    have := Real.exp_pos (-K.s1 * ((nyOf L H : ℝ) - K.H0))
    have := Real.exp_pos (-K.s2 * ((nyOf L H : ℝ) - K.H0))
    positivity
  · simp only [BoundConsts.eval, Function.comp]
    have k1 := key K.C1 K.s1 H hC1
    have k2 := key K.C2 K.s2 H hC2
    linarith

/-- **Square codes, `2K + 3` types**: the 2D lemma, `HtypeK` and `HstatK` (at `q* ≤ 1/2`) give, for every
`q ∈ [0, q*]`, ML failure probabilities of the square planar codes of side `H` (distance `H + 1`) tending to `0`. -/
theorem S3Fam.pML_square_tendsto_zeroK (fam : S3Fam) (K n0 : ℕ) (h5 : 5 ≤ n0) (hn0 : 2 * K + 2 ≤ n0)
    (dec : DecoderFamily fam.L) (BK : BoundConsts) (hC1 : 0 ≤ BK.C1) (hC2 : 0 ≤ BK.C2) (hs1 : 0 < BK.s1)
    (hs2 : 0 < BK.s2) {qs ε : ℝ} (hqs0 : 0 ≤ qs) (hqs : qs ≤ 1 / 2) (hK : 2 * K + 3 ≤ BK.nyMin)
    (h2d : fam.H2D dec BK qs ε) (htype : fam.HtypeK K qs) (hstat : fam.HstatK K qs ε) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ qs) :
    Tendsto (fun H : ℕ => pMLPlanar (H - 1) (H - 1) q) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (evalN_tendsto_zero BK hC1 hC2 hs1 hs2 n0 fam.hL)
    (Eventually.of_forall fun H => pMLPlanar_nonneg _ _ hq0 (by linarith)) ?_
  filter_upwards [eventually_ge_atTop (BK.nyMin * fam.L + 1)] with H hH
  exact fam.theoremB_of_hypsK K n0 h5 hn0 dec BK hqs0 hqs hK h2d htype hstat hq (by omega) (by omega)

end QECML
