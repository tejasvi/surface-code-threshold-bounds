import QECML.TwoD.STFam

/-!
# Stacked T2*: the tracked walk values

For packed walk tables `tw` (one per value class) that pass the kernel's walk checks at every step class (`chkTW`)
and stay below the far values `W0` (`chkLe`), the walk values `WwST` (the table inside the box `|u|∞ ≤ 11`,
`W∞ = W0 - 1` outside) satisfy the one-move inequality of the tracked witness automaton `witAutTG` at every
displacement and block (`walk_ST`); with the mark the walk value is the tracked lookup (`flag_WwST`).
-/

open Finset Classical

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- **The walk values**: the packed walk table at the displacement `u` inside the box `|u|∞ ≤ 11`, `W∞ = W0 - 1`
outside, at the value class of the block. -/
noncomputable def WwST (G : S3Geom) (tw : ℕ → ℕ) (u : ℤ × ℤ) (b : G.Block) : ℝ :=
  if linf u ≤ 11 then (STk.lk (tw (vixB G b)) (bix u + 1) : ℝ) / 1000000000000
  else ((STk.w0F (vixB G b) - 1000000000000 : ℕ) : ℝ) / 1000000000000

theorem WwST_nonneg (tw : ℕ → ℕ) (u : ℤ × ℤ) (b : G.Block) : 0 ≤ WwST G tw u b := by
  unfold WwST
  split_ifs <;> positivity

theorem vixB_lt (b : G.Block) : vixB G b < 2601 := by
  unfold vixB
  rw [STk.vix_eq]
  omega

theorem bix_lt {w : ℤ × ℤ} (h : linf w ≤ 11) : bix w < 529 := by
  simp only [linf, max_le_iff] at h
  unfold bix
  omega

/-- The far walk value of a block is at least `1` (`· 10¹²`). -/
theorem w0_ge (hU : KU) (b : G.Block) : 1000000000000 ≤ STk.w0F (vixB G b) := by
  obtain ⟨-, -, -, -, h5, -⟩ := ckU hU b
  omega

/-- **The mark and the walk value** at a displacement `w`: the tracked lookup of the walk table (`· 10⁻¹²`). -/
theorem flag_WwST (hU : KU) (tw : ℕ → ℕ) (w : ℤ × ℤ) (b : G.Block) :
    (if 12 ≤ linf w then (1 : ℝ) else 0) + WwST G tw w b =
      (wlN tw STk.w0F w (vixB G b) : ℝ) / 1000000000000 := by
  have hw0 := w0_ge hU b
  unfold WwST wlN
  by_cases h : linf w ≤ 11
  · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h, zero_add]
  · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_right h, Nat.cast_sub hw0]
    push_cast
    ring

/-- The tracked lookups stay below the far values. -/
theorem wlN_le {T F : ℕ → ℕ} (hLe : ∀ c, c < 2601 → ∀ k, k < 529 → STk.lk (T c) (k + 1) ≤ F c) (w : ℤ × ℤ)
    {c : ℕ} (hc : c < 2601) : wlN T F w c ≤ F c := by
  unfold wlN
  split_ifs with h
  · exact hLe c hc _ (bix_lt h)
  · exact le_rfl

/-- **The walk values** satisfy the one-move inequality of `witAutTG` at every displacement and block. -/
theorem walk_ST (hD : G.D = 6) (hU : KU) {tw : ℕ → ℕ}
    (hTW : ∀ a, a < 61 → ∀ b, b < 61 → STk.chkTW tw STk.w0F STk.lxF a b = true)
    (hLe : ∀ c, c < 2601 → ∀ k, k < 529 → STk.lk (tw c) (k + 1) ≤ STk.w0F c)
    (u : ℤ × ℤ) (cur : G.Block) :
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 5),
      epsB G (869/181) 3.62e-4 b * ((if 16 + 2 - G.D ≤ linf (u + disp cur b) then (1 : ℝ) else 0) +
        WwST G tw (u + disp cur b) b) +
    ∑ b ∈ univ.filter (fun b => G.D ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ G.D - 1 + 16),
      epsB G (869/181) 3.62e-4 b * exST G .B b ≤ WwST G tw u cur := by
  rw [show G.D - 1 + 5 = 10 by omega, show G.D - 1 + 16 = 21 by omega, show 16 + 2 - G.D = 12 by omega, hD]
  have hfl : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
      epsB G (869/181) 3.62e-4 b * ((if 12 ≤ linf (u + disp cur b) then (1 : ℝ) else 0) + WwST G tw (u + disp cur b) b) =
      epsB G (869/181) 3.62e-4 b * ((wlN tw STk.w0F (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) := by
    intro b _
    rw [flag_WwST hU tw]
  rw [Finset.sum_congr rfl hfl]
  have hX : ∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
      epsB G (869/181) 3.62e-4 b * exST G .B b =
      (∑ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 21),
        epsB G (869/181) 3.62e-4 b * (STk.xbF (vixB G b) : ℝ)) / 1000000000000 := sum_valST _ _ _
  rw [hX]
  obtain ⟨-, -, -, -, h5, -, -, -, -, hlx, -⟩ := ckU hU cur
  have hl := red_N1_ST cur STk.xbF
  have hlx' := nat_le_real_ST hlx
  by_cases hu : linf u ≤ 11
  · have hu' : u.1.natAbs ≤ 11 ∧ u.2.natAbs ≤ 11 := by simpa only [linf, max_le_iff] using hu
    have hs := walk_steps tw STk.w0F hu cur
    have hk := STk.chkTW_spec (hTW (min cur.1.val 60) (by omega) (min (G.nx - 1 - cur.1.val) 60) (by omega))
      ((u.1 + 11).toNat) (by omega) ((u.2 + 11).toNat) (by omega)
    rw [vix_cc 60 (by norm_num), six_cc 60 (by norm_num)] at hk
    have hk' := nat_le_real_ST hk
    push_cast at hk'
    have hW : WwST G tw u cur =
        (STk.lk (tw (vixB G cur)) ((u.1 + 11).toNat * 23 + (u.2 + 11).toNat + 1) : ℝ) / 1000000000000 := by
      unfold WwST bix
      rw [ite_eq_left hu]
    rw [hW]
    linarith
  · have hstep : ∀ b ∈ univ.filter (fun b => 6 ≤ G.blockDist cur b ∧ G.blockDist cur b ≤ 10),
        epsB G (869/181) 3.62e-4 b * ((wlN tw STk.w0F (u + disp cur b) (vixB G b) : ℝ) / 1000000000000) ≤
        epsB G (869/181) 3.62e-4 b * (STk.w0F (vixB G b) : ℝ) / 1000000000000 := by
      intro b _
      have h := wlN_le hLe (u + disp cur b) (vixB_lt b)
      have h' : (wlN tw STk.w0F (u + disp cur b) (vixB G b) : ℝ) ≤ (STk.w0F (vixB G b) : ℝ) := by exact_mod_cast h
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h' (by norm_num)) (epsB_ST_nonneg b)
    have hs2 := Finset.sum_le_sum hstep
    rw [← Finset.sum_div] at hs2
    have hn0 := red_N0_ST cur STk.w0F
    have h5' := nat_le_real_ST h5
    push_cast at h5'
    have hw0 := w0_ge hU cur
    have hW : WwST G tw u cur = ((STk.w0F (vixB G cur) : ℝ) - 1000000000000) / 1000000000000 := by
      unfold WwST
      rw [ite_eq_right hu, Nat.cast_sub hw0]
      push_cast
      ring
    rw [hW]
    linarith

end S3Geom

end QECML
