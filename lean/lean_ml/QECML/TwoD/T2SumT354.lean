import QECML.TwoD.T2Sum
import QECML.TwoD.T2FacT354
import QECML.TwoD.T2SumK2

/-!
# The T2 summation at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`: the row sum and the top-part sum

`QECML.TwoD.T2Sum` at `ε = 3.54e-4`, `s = 0.015` (`λ = 0.028`, `μ = 0.0294`, `s = 0.015`); the family keys
and the key weights are those of `T2Sum`.

* `row_sum_leT354`: jumps into one row at or above the cover weigh at most `Sx = (1 + qUpT354)/(1 - qUpT354)`.
* `top_sum_leT354`: the top parts entered from a cover weigh at most `topBT354 ex = J · ε · 4.3927 + Sx`, with
  `J = JbdT354` (jump with `(R)`, `|v|∞ ≥ 12`) or `JFbdT354` (exempt jump).
-/


open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

theorem jwt_eq_jwT354 (c e : G.Block) : jwt 0.028 0.015 c e = jwT354 c e := by
  simp only [jwt, jwT354]
  rfl

/-- **Jumps into one row at or above the cover**: at most `Sx = (1 + qUpT354)/(1 - qUpT354)`. -/
theorem row_sum_leT354 (c : G.Block) (y : Fin G.ny) (hy : c.2.val ≤ y.val) (E : Finset G.Block)
    (hE : ∀ e ∈ E, e.2 = y) : ∑ e ∈ E, jwt 0.028 0.015 c e ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := by
  obtain ⟨hq0, hq1, -⟩ := rq_boundsT354
  have hle : ∀ e ∈ E, jwt 0.028 0.015 c e ≤ (qUpT354 : ℝ) ^ ((e.1.val : ℤ) - c.1.val).natAbs := by
    intro e he
    have hey := hE e he
    have hdy : c.2.val ≤ e.2.val := by rw [hey]; exact hy
    have hb : bl1 c e = ((e.1.val : ℤ) - c.1.val).natAbs + (e.2.val - c.2.val) := by
      simp only [bl1, ndist_eq_natAbs]
      omega
    unfold jwt
    rw [hb]
    have e1 : -0.028 * ((((e.1.val : ℤ) - c.1.val).natAbs + (e.2.val - c.2.val) : ℕ) : ℝ) +
        0.015 * ((e.2.val : ℝ) - (c.2.val : ℝ)) ≤ ((((e.1.val : ℤ) - c.1.val).natAbs : ℕ) : ℝ) * (-0.028) := by
      have h1 : ((e.2.val - c.2.val : ℕ) : ℝ) = (e.2.val : ℝ) - (c.2.val : ℝ) := by
        rw [Nat.cast_sub hdy]
      push_cast
      rw [h1]
      have h2 : (0 : ℝ) ≤ (e.2.val : ℝ) - (c.2.val : ℝ) := by
        have : ((c.2.val : ℕ) : ℝ) ≤ ((e.2.val : ℕ) : ℝ) := by exact_mod_cast hdy
        linarith
      nlinarith
    refine (Real.exp_le_exp.2 e1).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_lam_leT354 _
  have hinj : ∀ e ∈ E, ∀ e' ∈ E, ((e.1.val : ℤ) - c.1.val) = ((e'.1.val : ℤ) - c.1.val) → e = e' := by
    intro e he e' he' h
    exact Prod.ext (Fin.ext (by omega)) (by rw [hE e he, hE e' he'])
  calc ∑ e ∈ E, jwt 0.028 0.015 c e ≤ ∑ e ∈ E, (qUpT354 : ℝ) ^ ((e.1.val : ℤ) - c.1.val).natAbs :=
        Finset.sum_le_sum hle
    _ = ∑ x ∈ E.image (fun e : G.Block => ((e.1.val : ℤ) - c.1.val)), (qUpT354 : ℝ) ^ x.natAbs :=
        (Finset.sum_image (f := fun x : ℤ => (qUpT354 : ℝ) ^ x.natAbs) hinj).symm
    _ ≤ (1 + (qUpT354 : ℝ)) / (1 - qUpT354) := sum_abs_pow_le hq0 hq1 _

/-- The validity of a top part entered from a cover (the jump has `(R)` unless exempt). -/
def TopOKT354 (ex : Bool) (c et : G.Block) (mst : List G.Move) (tf : Bool) : Prop :=
  if tf then (ex = false → 12 ≤ G.blockDist c et) ∧ GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A et mst
  else mst = [] ∧ et.2.val + 1 = G.ny

/-- The top factor: `J ε 4.3927 + Sx`, with `J = JbdT354` (jump with `(R)`) or `JFbdT354` (exempt jump). -/
noncomputable def topBT354 (ex : Bool) : ℝ :=
  (if ex then JFbdT354 else JbdT354) * 3.54e-4 * 4.3927 + (1 + (qUpT354 : ℝ)) / (1 - qUpT354)

theorem JbdT354_nonneg : 0 ≤ JbdT354 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  unfold JbdT354
  have h1 : 0 ≤ (1 - (qUpT354 : ℝ)) := by linarith
  have h2 : 0 ≤ (1 - (qpUpT354 : ℝ)) := by linarith
  have h3 : 0 ≤ (1 - (qmUpT354 : ℝ)) := by linarith
  have hs : 0 ≤ ∑ k ∈ Finset.range 12, (qUpT354 : ℝ) ^ k + ∑ k ∈ Finset.Icc 1 11, (qUpT354 : ℝ) ^ k :=
    add_nonneg (Finset.sum_nonneg fun k _ => pow_nonneg hq0 k) (Finset.sum_nonneg fun k _ => pow_nonneg hq0 k)
  positivity

theorem JFbdT354_nonneg : 0 ≤ JFbdT354 := by
  obtain ⟨hq0, hq1, hp0, hp1, hm0, hm1⟩ := rq_boundsT354
  unfold JFbdT354
  have h1 : 0 ≤ (1 - (qUpT354 : ℝ)) := by linarith
  have h2 : 0 ≤ (1 - (qpUpT354 : ℝ)) := by linarith
  have h3 : 0 ≤ (1 - (qmUpT354 : ℝ)) := by linarith
  positivity

/-- **The top-part sum**: over any finite set of valid top parts entered from `c`, the weights sum to at most
`topBT354 ex`. -/
theorem top_sum_leT354 (hD : G.D = 6) (ex : Bool) (c : G.Block) (T : Finset (G.Block × List G.Move × Bool))
    (hT : ∀ t ∈ T, TopOKT354 ex c t.1 t.2.1 t.2.2) :
    ∑ t ∈ T, wTop 3.54e-4 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 ≤ topBT354 ex := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => t.2.2 = true)]
  unfold topBT354
  refine add_le_add ?_ ?_
  · -- counted top roots: J ε 4.3927
    set T1 := T.filter (fun t => t.2.2 = true) with hT1
    have hw : ∀ t ∈ T1, wTop 3.54e-4 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 =
        3.54e-4 * jwt 0.028 0.015 c t.1 * gwt (t2g 3.54e-4 0.0294 0.015) t.1 t.2.1 := by
      intro t ht
      rw [wTop_eq, ite_eq_left (Finset.mem_filter.1 ht).2]
    rw [Finset.sum_congr rfl hw, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := T1.image Prod.fst)
      (fun t ht => Finset.mem_image_of_mem _ ht)]
    have hfib : ∀ et ∈ T1.image Prod.fst, ∑ t ∈ T1 with t.1 = et,
        3.54e-4 * jwt 0.028 0.015 c t.1 * gwt (t2g 3.54e-4 0.0294 0.015) t.1 t.2.1 ≤ jwt 0.028 0.015 c et * (3.54e-4 * 4.3927) := by
      intro et _
      have heq : ∀ t ∈ T1.filter (fun t => t.1 = et), 3.54e-4 * jwt 0.028 0.015 c t.1 *
          gwt (t2g 3.54e-4 0.0294 0.015) t.1 t.2.1 = 3.54e-4 * jwt 0.028 0.015 c et *
          (gwt (t2g 3.54e-4 0.0294 0.015) et t.2.1 * (fun _ => (1 : ℝ)) (finalSt .A et t.2.1)) := by
        intro t ht
        rw [(Finset.mem_filter.1 ht).2]
        ring
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
      -- the top route words from `et`, injectively by their move lists
      have hinj : Set.InjOn (fun t : G.Block × List G.Move × Bool => t.2.1)
          ((T1.filter (fun t => t.1 = et) : Finset _) : Set (G.Block × List G.Move × Bool)) := by
        intro t ht t' ht' h
        have h1 := (Finset.mem_filter.1 ht).2
        have h2 := (Finset.mem_filter.1 ht').2
        have h3 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2
        have h4 := (Finset.mem_filter.1 (Finset.mem_filter.1 ht').1).2
        exact Prod.ext (h1.trans h2.symm) (Prod.ext h (h3.trans h4.symm))
      rw [← Finset.sum_image (f := fun r => gwt (t2g 3.54e-4 0.0294 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r))
        hinj]
      set R := (T1.filter (fun t => t.1 = et)).image (fun t : G.Block × List G.Move × Bool => t.2.1)
      have hR : ∀ r ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A et r ∧ r.length ≤ R.sup List.length := by
        intro r hr
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hr
        have htT := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1
        have htf := (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).2
        have hte := (Finset.mem_filter.1 ht).2
        have hok := hT t htT
        unfold TopOKT354 at hok
        rw [ite_eq_left htf] at hok
        refine ⟨hte ▸ hok.2, Finset.le_sup (f := List.length) hr⟩
      have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g_nonneg (ε := 3.54e-4) (by norm_num) 0.0294 0.015)
        (e := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (R.sup List.length) .A et R hR
      have h2 := route_any_leT354 hD (R.sup List.length) .A et
      have hj := jwt_nonneg 0.028 0.015 c et
      have h3 : ∑ r ∈ R, gwt (t2g 3.54e-4 0.0294 0.015) et r * (fun _ => (1 : ℝ)) (finalSt .A et r) ≤ 4.3927 :=
        h1.trans h2
      nlinarith
    calc ∑ et ∈ T1.image Prod.fst, ∑ t ∈ T1 with t.1 = et,
          3.54e-4 * jwt 0.028 0.015 c t.1 * gwt (t2g 3.54e-4 0.0294 0.015) t.1 t.2.1
        ≤ ∑ et ∈ T1.image Prod.fst, jwt 0.028 0.015 c et * (3.54e-4 * 4.3927) := Finset.sum_le_sum hfib
      _ = (∑ et ∈ T1.image Prod.fst, jwt 0.028 0.015 c et) * (3.54e-4 * 4.3927) := by rw [Finset.sum_mul]
      _ ≤ (if ex then JFbdT354 else JbdT354) * (3.54e-4 * 4.3927) := by
          refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
          simp only [jwt_eq_jwT354]
          cases ex with
          | true => exact jump_full_leT354 c _
          | false =>
            refine jump_leT354 c _ fun et het => ?_
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 het
            have hok := hT t (Finset.mem_filter.1 ht).1
            unfold TopOKT354 at hok
            rw [ite_eq_left (Finset.mem_filter.1 ht).2] at hok
            exact hok.1 rfl
      _ = (if ex then JFbdT354 else JbdT354) * 3.54e-4 * 4.3927 := by ring
  · -- uncounted top roots in the top row: Sx
    set T2 := T.filter (fun t => ¬ t.2.2 = true) with hT2
    have hw : ∀ t ∈ T2, wTop 3.54e-4 0.028 0.0294 0.015 c t.1 t.2.1 t.2.2 = jwt 0.028 0.015 c t.1 := by
      intro t ht
      have htf := (Finset.mem_filter.1 ht).2
      have hok := hT t (Finset.mem_filter.1 ht).1
      unfold TopOKT354 at hok
      rw [ite_eq_right htf] at hok
      rw [wTop_eq, ite_eq_right htf, hok.1]
      simp [gwt]
    rw [Finset.sum_congr rfl hw]
    have hny : 1 ≤ G.ny := G.hny
    have hinj : Set.InjOn (fun t : G.Block × List G.Move × Bool => t.1) ((T2 : Finset _) : Set _) := by
      intro t ht t' ht' h
      have hf1 := (Finset.mem_filter.1 ht).2
      have hf2 := (Finset.mem_filter.1 ht').2
      have hok1 := hT t (Finset.mem_filter.1 ht).1
      have hok2 := hT t' (Finset.mem_filter.1 ht').1
      unfold TopOKT354 at hok1 hok2
      rw [ite_eq_right hf1] at hok1
      rw [ite_eq_right hf2] at hok2
      have e3 : t.2.2 = t'.2.2 := by
        cases h1 : t.2.2 <;> cases h2 : t'.2.2 <;> simp_all
      exact Prod.ext h (Prod.ext (hok1.1.trans hok2.1.symm) e3)
    rw [← Finset.sum_image (f := fun e => jwt 0.028 0.015 c e) hinj]
    refine row_sum_leT354 c ⟨G.ny - 1, by omega⟩ (by have := c.2.isLt; simp; omega) _ fun e he => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 he
    have hok := hT t (Finset.mem_filter.1 ht).1
    unfold TopOKT354 at hok
    rw [ite_eq_right (Finset.mem_filter.1 ht).2] at hok
    exact Fin.ext (by simp; omega)

end S3Geom

end QECML
