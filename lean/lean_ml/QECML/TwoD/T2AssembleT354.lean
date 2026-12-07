import QECML.TwoD.T2Assemble
import QECML.TwoD.T2TransferT354
import QECML.TwoD.T2AssembleK2

/-!
# The T2 summation at `(D, a0, a1) = (6, 5, 16)`, `ε = 3.54e-4`: the skeleton class meets the transfer

`QECML.TwoD.T2Assemble` at `ε = 3.54e-4`, `s = 0.015`.

* `tailOK_ofT354`: the tail of a valid skeleton is a valid tail (`(R)`: block distance at least `16 + 2 - D = 12`).
* `bot_sum_leT354`: the bottom routes from a block weigh at most `1.9543`.
-/


open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The tail of a valid skeleton is a valid tail. -/
theorem tailOK_ofT354 (hD : G.D = 6) (et : G.Block) (mst : List G.Move) (tf : Bool)
    (htop : tf = true → GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A et mst)
    (htopF : tf = false → mst = [] ∧ et.2.val + 1 = G.ny) :
    ∀ (fams : List (G.CRoute × G.Wit)) (ex : Bool) (c : G.Block),
      (∀ f ∈ fams, f.1.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) ∧ f.2.OK G.D (G.D - 1 + 5) (G.D - 1 + 16) (16 + 2 - G.D) f.1) →
      (∀ i (hi : i < (jumpsFrom c fams et).length), (ex = false ∨ i ≠ 0) →
        (tf = true ∨ i + 1 ≠ (jumpsFrom c fams et).length) →
          16 + 2 - G.D ≤ G.blockDist ((jumpsFrom c fams et)[i]).1 ((jumpsFrom c fams et)[i]).2) →
      TailOKT354 ex c (fams.map famKey) et mst tf
  | [], ex, c, _, hR => by
    show TopOKT354 ex c et mst tf
    unfold TopOKT354
    cases tf with
    | true =>
      rw [ite_eq_left rfl]
      refine ⟨fun hex => ?_, htop rfl⟩
      have h := hR 0 (by simp [jumpsFrom_nil]) (Or.inl hex) (Or.inl rfl)
      simp only [jumpsFrom_nil, List.getElem_cons_zero] at h
      rw [hD] at h
      exact h
    | false =>
      rw [ite_eq_right (by simp)]
      exact htopF rfl
  | f :: rest, ex, c, hfam, hR => by
    have hlen : (jumpsFrom c (f :: rest) et).length = (jumpsFrom f.1.last rest et).length + 1 := by
      rw [jumpsFrom_cons, List.length_cons]
    have hlen1 : 1 ≤ (jumpsFrom f.1.last rest et).length := by
      simp [jumpsFrom]
    refine ⟨fun hex => ?_, ⟨f, rfl, rfl, hfam f List.mem_cons_self⟩, ?_⟩
    · have h := hR 0 (by omega) (Or.inl hex) (Or.inr (by omega))
      simp only [jumpsFrom_cons, List.getElem_cons_zero] at h
      rw [hD] at h
      exact h
    · refine tailOK_ofT354 hD et mst tf htop htopF rest false f.1.last
        (fun g hg => hfam g (List.mem_cons_of_mem _ hg)) fun i hi _ htf => ?_
      have h := hR (i + 1) (by omega) (Or.inr (by omega)) (by
        rcases htf with h | h
        · exact Or.inl h
        · exact Or.inr (by omega))
      simp only [jumpsFrom_cons, List.getElem_cons_succ] at h
      exact h

/-- **Bottom routes**: grammar words from `A` that do not end with a link weigh at most `1.9543`. -/
theorem bot_sum_leT354 (hD : G.D = 6) (b0 : G.Block) (R : Finset (List G.Move))
    (hR : ∀ ms ∈ R, GramFrom G.D (G.D - 1 + 5) (G.D - 1 + 16) .A b0 ms ∧ ∀ m ∈ ms.getLast?, ¬ m.isLink) :
    ∑ ms ∈ R, gwt (t2g 3.54e-4 0.0294 0.015) b0 ms ≤ 1.9543 := by
  set e : GState → ℝ := fun X => match X with | .A => 1 | .B => 0 | .C => 1 with he
  have heq : ∀ ms ∈ R, gwt (t2g 3.54e-4 0.0294 0.015) b0 ms = gwt (t2g 3.54e-4 0.0294 0.015) b0 ms * e (finalSt .A b0 ms) := by
    intro ms hms
    have hne := finalSt_ne_B .A b0 ms (fun _ => by simp) (hR ms hms).2
    have h1 : e (finalSt .A b0 ms) = 1 := by
      rw [he]
      cases h : finalSt .A b0 ms with
      | A => rfl
      | B => exact absurd h hne
      | C => rfl
    rw [h1, mul_one]
  rw [Finset.sum_congr rfl heq]
  have h1 := sum_gwtE_le G.D (G.D - 1 + 5) (G.D - 1 + 16) (t2g_nonneg (ε := 3.54e-4) (by norm_num) 0.0294 0.015)
    (e := e) (fun X => by rw [he]; cases X <;> norm_num) (R.sup List.length) .A b0 R
    fun ms hms => ⟨(hR ms hms).1, Finset.le_sup (f := List.length) hms⟩
  have h2 := route_noB_leT354 hD (R.sup List.length) .A b0
  rw [he] at h1
  exact h1.trans h2

end S3Geom

end QECML
