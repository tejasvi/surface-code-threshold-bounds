import QECML.S3.TypesK
import QECML.S3.TypeFromCov

/-!
# Block types from translation covariance, for `K = ⌊R/L⌋ + 1` (`2K + 3` types)

`htype_of_hcovK`: if `⌊R/L⌋ + 1 = K`, translation covariance (`Hcov`) implies `HtypeK K`: every sampled block of
every code with `n_x ≥ 2K + 2`, `n_y ≥ 2K + 3` has the bad probability of its type's reference block on the
`(2K + 3) × (2K + 3)` reference code. This is `htype_of_hcov` (`K = 1`, `R < L`) with the windows of `N_1(c)` reaching
up to `K` blocks beyond `N_1(c)` (`R < K L`).

* `prob_bad_emb`: along an embedding of one code of the family into another, a block in the rows `K + 1 .. n_y' - K - 2`
  of the smaller code has the bad probability of its image, provided that on each side in `x` the embedding is
  aligned with the larger code or the block lies far enough inside (`K + 1` columns on the left, `K + 2` on the right).
* For `n_x ≥ 2K + 3` the reference code is embedded so that the reference block lands on `c`: aligned with the left
  side for the types `L0, …, LK`, with the right side for `RK, …, R0`, and inside for the bulk. For `n_x = 2K + 2`
  (no bulk column) both codes contain the code of `(2K + 2) × (2K + 3)` blocks: it is embedded into the reference
  code aligned left for the types `L0, …, LK` and aligned right for `RK, …, R0`.
-/

namespace QECML

/-- One coordinate: a check within distance `R < K L` of a block's interval lies within `K` blocks of it. -/
theorem div_near_of_dist1 {L R K x a : ℕ} (hL : 0 < L) (hRK : R < K * L) (h1 : a * L ≤ x + R)
    (h2 : x + 1 ≤ a * L + L + R) : a ≤ x / L + K ∧ x / L ≤ a + K := by
  have e1 := Nat.lt_div_mul_add (a := x) (b := L) hL
  have e2 := Nat.div_mul_le_self x L
  constructor
  · by_contra hlt
    have hm : (x / L + K + 1) * L ≤ a * L := Nat.mul_le_mul_right L (by omega)
    have he : (x / L + K + 1) * L = x / L * L + K * L + L := by ring
    omega
  · have hlt : x < (a + K + 1) * L := by
      have he : (a + K + 1) * L = a * L + K * L + L := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hL).2 hlt
    omega

/-- Coordinates of a check whose block column lies in `[a, a + n - 1]`. -/
theorem coord_recoverN {x L a n : ℕ} (hL : 0 < L) (h1 : a ≤ x / L) (h2 : x / L + 1 ≤ a + n) :
    L * a ≤ x ∧ x - L * a < n * L := by
  have e1 := Nat.mul_div_le x L
  have e2 := Nat.lt_mul_div_succ x hL
  have e3 := Nat.mul_le_mul_left L h1
  have e4 : L * (x / L + 1) ≤ L * (a + n) := Nat.mul_le_mul_left L h2
  have e5 : L * (a + n) = L * a + n * L := by ring
  omega

namespace S3Fam

variable (fam : S3Fam)

/-- **Transport of the bad probability along an embedding** (`R < K L`). Let `ι` embed the code `n_x' × n_y'` into the
code `n_x × n_y`, and let `c₀` lie in the rows `K + 1 .. n_y' - K - 2` of the smaller code. If on the left the embedding
is aligned (`ι.a = 0`) or `c₀` lies in a column `≥ K + 1`, and on the right it is aligned (`n_x' + ι.a = n_x`) or
`c₀` lies in a column `≤ n_x' - K - 2`, then `Hcov` gives `c₀` and its image the same bad probability. -/
theorem prob_bad_emb (hcov : fam.Hcov) (q : ℝ) {K : ℕ} (hK1 : 1 ≤ K) (hRK : fam.R < K * fam.L)
    {nx ny nx' ny' : ℕ} (hnx : 1 ≤ nx) (hny : 1 ≤ ny) (hnx' : 1 ≤ nx') (hny' : 1 ≤ ny')
    (ι : S3Geom.Emb (fam.geom nx' ny' hnx' hny') (fam.geom nx ny hnx hny))
    (c0 : (fam.geom nx' ny' hnx' hny').Block) (hr1 : K + 1 ≤ c0.2.val) (hr2 : c0.2.val + K + 2 ≤ ny')
    (hxl : ι.a = 0 ∨ K + 1 ≤ c0.1.val) (hxr : nx' + ι.a = nx ∨ c0.1.val + K + 2 ≤ nx') :
    prob (bernProd q) (fun E => (fam.stage1 nx ny hnx hny).bad E (ι.B c0)) =
      prob (bernProd q) (fun E => (fam.stage1 nx' ny' hnx' hny').bad E c0) := by
  have hL1 : 1 ≤ fam.L := fam.hL
  have hLpos : 0 < fam.L := by omega
  have hc1 : c0.1.val < nx' := c0.1.isLt
  have hiw : nx' + ι.a ≤ nx := ι.hw
  have hih : ny' + ι.b ≤ ny := ι.hh
  have hLbh : fam.L * ι.b + ny' * fam.L ≤ ny * fam.L := by
    have h := Nat.mul_le_mul_right fam.L hih
    have e : (ny' + ι.b) * fam.L = fam.L * ι.b + ny' * fam.L := by ring
    omega
  have hwG : nx * fam.L - 1 + 1 = nx * fam.L := (fam.geom nx ny hnx hny).w_succ
  have hhG : ny * fam.L - 1 + 1 = ny * fam.L := (fam.geom nx ny hnx hny).h_succ
  have hwG' : nx' * fam.L - 1 + 1 = nx' * fam.L := (fam.geom nx' ny' hnx' hny').w_succ
  have hhG' : ny' * fam.L - 1 + 1 = ny' * fam.L := (fam.geom nx' ny' hnx' hny').h_succ
  -- congruence of the blocks of `N_1(c₀)`
  have hcongr : ∀ b : (fam.geom nx' ny' hnx' hny').Block,
      (fam.geom nx' ny' hnx' hny').blockDist b c0 ≤ 1 → ι.Congr b := by
    intro b hb'
    obtain ⟨h1, h2, h3, h4⟩ := blockDist_le_one hb'
    refine ⟨fun h0 => ?_, fun h5 => ?_, fun h0 => ?_, fun h5 => ?_⟩
    · rcases hxl with h | h
      · exact h
      · omega
    · change b.1.val + 1 = nx' at h5
      change nx' + ι.a = nx
      rcases hxr with h | h
      · exact h
      · omega
    · omega
    · change b.2.val + 1 = ny' at h5
      omega
  -- the windows of `N_1(ι c₀)` lie in the embedded region
  have hK1' : ∀ v : (fam.geom nx ny hnx hny).V,
      (∃ b : (fam.geom nx ny hnx hny).Block,
        (fam.geom nx ny hnx hny).blockDist b (ι.B c0) ≤ 1 ∧
        (fam.geom nx ny hnx hny).distVB v b ≤ (fam.geom nx ny hnx hny).R) →
      ∃ v', ι.V v' = v := by
    rintro v ⟨b, hb', hd⟩
    obtain ⟨h1, h2, h3, h4⟩ := blockDist_le_one hb'
    change b.1.val ≤ c0.1.val + ι.a + 1 at h1
    change c0.1.val + ι.a ≤ b.1.val + 1 at h2
    change b.2.val ≤ c0.2.val + ι.b + 1 at h3
    change c0.2.val + ι.b ≤ b.2.val + 1 at h4
    obtain ⟨d1, d2, d3, d4⟩ := distVB_bounds hd
    change b.1.val * fam.L ≤ v.1.val + fam.R at d1
    change v.1.val + 1 ≤ b.1.val * fam.L + fam.L + fam.R at d2
    change b.2.val * fam.L ≤ v.2.val + fam.R at d3
    change v.2.val + 1 ≤ b.2.val * fam.L + fam.L + fam.R at d4
    obtain ⟨g1, g2⟩ := div_near_of_dist1 hLpos hRK d1 d2
    obtain ⟨g3, g4⟩ := div_near_of_dist1 hLpos hRK d3 d4
    have gxl : v.1.val / fam.L < nx := (Nat.div_lt_iff_lt_mul hLpos).2 (by
      have := v.1.isLt; change v.1.val < nx * fam.L - 1 + 1 at this; omega)
    have hc1' : ι.a ≤ v.1.val / fam.L ∧ v.1.val / fam.L + 1 ≤ ι.a + nx' := by
      generalize v.1.val / fam.L = gx at g1 g2 gxl ⊢
      rcases hxl with hl | hl <;> rcases hxr with hr | hr <;> omega
    have hc2' : ι.b ≤ v.2.val / fam.L ∧ v.2.val / fam.L + 1 ≤ ι.b + ny' := by
      generalize v.2.val / fam.L = gy at g3 g4 ⊢
      omega
    obtain ⟨x1, x2⟩ := coord_recoverN hLpos hc1'.1 hc1'.2
    obtain ⟨y1, y2⟩ := coord_recoverN hLpos hc2'.1 hc2'.2
    refine ⟨(⟨v.1.val - fam.L * ι.a, by show _ < nx' * fam.L - 1 + 1; omega⟩,
      ⟨v.2.val - fam.L * ι.b, by show _ < ny' * fam.L - 1 + 1; omega⟩), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · show v.1.val - fam.L * ι.a + fam.L * ι.a = v.1.val
      omega
    · show v.2.val - fam.L * ι.b + fam.L * ι.b = v.2.val
      omega
  -- the window checks of `N_1(c₀)` in the smaller code
  have hW : ∀ v' : (fam.geom nx' ny' hnx' hny').V, Stage1.InW c0 v' →
      1 ≤ v'.2.val ∧ v'.2.val + 2 ≤ ny' * fam.L ∧ (K + 1 ≤ c0.1.val → 1 ≤ v'.1.val) ∧
        (c0.1.val + K + 2 ≤ nx' → v'.1.val + 2 ≤ nx' * fam.L) := by
    rintro v' ⟨b', hb', hd⟩
    obtain ⟨h1, h2, h3, h4⟩ := blockDist_le_one hb'
    obtain ⟨d1, d2, d3, d4⟩ := distVB_bounds hd
    change b'.1.val * fam.L ≤ v'.1.val + fam.R at d1
    change v'.1.val + 1 ≤ b'.1.val * fam.L + fam.L + fam.R at d2
    change b'.2.val * fam.L ≤ v'.2.val + fam.R at d3
    change v'.2.val + 1 ≤ b'.2.val * fam.L + fam.L + fam.R at d4
    have p1 : K * fam.L ≤ b'.2.val * fam.L := Nat.mul_le_mul_right _ (by omega)
    have p2 : (b'.2.val + 1 + K) * fam.L ≤ ny' * fam.L := Nat.mul_le_mul_right _ (by omega)
    have p2' : (b'.2.val + 1 + K) * fam.L = b'.2.val * fam.L + fam.L + K * fam.L := by ring
    refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩
    · have : K * fam.L ≤ b'.1.val * fam.L := Nat.mul_le_mul_right _ (by omega)
      omega
    · have p3 : (b'.1.val + 1 + K) * fam.L ≤ nx' * fam.L := Nat.mul_le_mul_right _ (by omega)
      have p3' : (b'.1.val + 1 + K) * fam.L = b'.1.val * fam.L + fam.L + K * fam.L := by ring
      omega
  have hK4 : ∀ v', Stage1.InW c0 v' →
      ∀ e' : (fam.geom nx' ny' hnx' hny').Ed, v' ∈ e'.ends → S3Geom.isBulk e' := by
    intro v' hv e' he'
    obtain ⟨r1, r2, -, -⟩ := hW v' hv
    rcases e' with ⟨x, y⟩ | ⟨x, y⟩ | x | x
    · trivial
    · trivial
    · simp only [PEdge.ends, Finset.mem_singleton] at he'
      rw [he'] at r1
      simp at r1
    · simp only [PEdge.ends, Finset.mem_singleton] at he'
      rw [he'] at r2
      simp only [Fin.val_last] at r2
      change ny' * fam.L - 1 + 2 ≤ ny' * fam.L at r2
      omega
  have hK3 : ∀ v', Stage1.InW c0 v' →
      ∀ e, ι.V v' ∈ PEdge.ends e → ∃ e', S3Geom.isBulk e' ∧ ι.E e' = e := by
    intro v' hv e he
    obtain ⟨r1, r2, c1, c2⟩ := hW v' hv
    have hv1 : v'.1.val < nx' * fam.L := by
      have := v'.1.isLt; change _ < nx' * fam.L - 1 + 1 at this; omega
    have hv2 : v'.2.val < ny' * fam.L := by
      have := v'.2.isLt; change _ < ny' * fam.L - 1 + 1 at this; omega
    rcases e with ⟨x, y⟩ | ⟨x, y⟩ | x | x
    · have hx : x.val < nx * fam.L - 1 := x.isLt
      simp only [PEdge.ends, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
        S3Geom.Emb.V_fst, S3Geom.Emb.V_snd, Fin.val_castSucc, Fin.val_succ] at he
      change (v'.1.val + fam.L * ι.a = x.val ∧ v'.2.val + fam.L * ι.b = y.val) ∨
        (v'.1.val + fam.L * ι.a = x.val + 1 ∧ v'.2.val + fam.L * ι.b = y.val) at he
      rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hlt : v'.1.val < nx' * fam.L - 1 := by
          rcases hxr with h | h
          · have e : (nx' + ι.a) * fam.L = fam.L * ι.a + nx' * fam.L := by ring
            rw [h] at e
            omega
          · have := c2 h
            omega
        refine ⟨.hor ⟨v'.1.val, hlt⟩ ⟨v'.2.val, by change _ < ny' * fam.L - 1 + 1; omega⟩, trivial, ?_⟩
        simp only [S3Geom.Emb.E, PEdge.hor.injEq, Fin.ext_iff]
        exact ⟨e1, e2⟩
      · have hge : 1 ≤ v'.1.val := by
          rcases hxl with h | h
          · rw [h, mul_zero] at e1
            omega
          · exact c1 h
        refine ⟨.hor ⟨v'.1.val - 1, by change _ < nx' * fam.L - 1; omega⟩
          ⟨v'.2.val, by change _ < ny' * fam.L - 1 + 1; omega⟩, trivial, ?_⟩
        simp only [S3Geom.Emb.E, PEdge.hor.injEq, Fin.ext_iff]
        constructor <;> omega
    · simp only [PEdge.ends, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff,
        S3Geom.Emb.V_fst, S3Geom.Emb.V_snd, Fin.val_castSucc, Fin.val_succ] at he
      change (v'.1.val + fam.L * ι.a = x.val ∧ v'.2.val + fam.L * ι.b = y.val) ∨
        (v'.1.val + fam.L * ι.a = x.val ∧ v'.2.val + fam.L * ι.b = y.val + 1) at he
      rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · refine ⟨.ver ⟨v'.1.val, by change _ < nx' * fam.L - 1 + 1; omega⟩
          ⟨v'.2.val, by change _ < ny' * fam.L - 1; omega⟩, trivial, ?_⟩
        simp only [S3Geom.Emb.E, PEdge.ver.injEq, Fin.ext_iff]
        exact ⟨e1, e2⟩
      · refine ⟨.ver ⟨v'.1.val, by change _ < nx' * fam.L - 1 + 1; omega⟩
          ⟨v'.2.val - 1, by change _ < ny' * fam.L - 1; omega⟩, trivial, ?_⟩
        simp only [S3Geom.Emb.E, PEdge.ver.injEq, Fin.ext_iff]
        constructor <;> omega
    · simp only [PEdge.ends, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, S3Geom.Emb.V_snd] at he
      have := he.2
      simp only [Fin.val_zero] at this
      omega
    · simp only [PEdge.ends, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, S3Geom.Emb.V_snd,
        Fin.val_last] at he
      have := he.2
      change v'.2.val + fam.L * ι.b = ny * fam.L - 1 at this
      omega
  -- covariance on `N_1(c₀)`
  have hcovOn : (fam.stage1 nx' ny' hnx' hny').CovOn (fam.stage1 nx ny hnx hny) ι
      (fun b => (fam.geom nx' ny' hnx' hny').blockDist b c0 ≤ 1) :=
    fun b hb' D e he hbulk => hcov nx ny nx' ny' hnx hny hnx' hny' ι b (hcongr b hb') D e he hbulk
  refine (prob_congr _ (fun E => ?_)).trans (prob_comp_inj q ι.E_inj _)
  exact Stage1.bad_iff_of_emb hcovOn hK1' hK3 hK4 E

/-- **Block types from translation covariance**, for `K = ⌊R/L⌋ + 1`: `Hcov` implies `HtypeK K`. -/
theorem htype_of_hcovK (K : ℕ) (hK : fam.R / fam.L + 1 = K) (hcov : fam.Hcov) (q : ℝ) : fam.HtypeK K q := by
  intro nx ny hnx hny c hc
  have hL1 : 1 ≤ fam.L := fam.hL
  have hLpos : 0 < fam.L := by omega
  have hK1 : 1 ≤ K := by rw [← hK]; exact Nat.le_add_left 1 _
  have hRK : fam.R < K * fam.L := by
    have h := Nat.lt_div_mul_add (a := fam.R) (b := fam.L) hLpos
    rw [← hK, add_mul, one_mul]
    exact h
  have hcol : c.1.val < nx := c.1.isLt
  obtain ⟨hrow2, hrow3⟩ := hc
  change fam.R / fam.L + 1 + 1 ≤ c.2.val at hrow2
  change c.2.val + (fam.R / fam.L + 1) + 2 ≤ ny at hrow3
  rw [hK] at hrow2 hrow3
  have hcases := refColK_cases (K := K) hcol
  obtain ⟨t, ht⟩ : ∃ t, (refColK K nx c.1.val).val = t := ⟨_, rfl⟩
  rw [ht] at hcases
  rcases Nat.lt_or_ge nx (2 * K + 3) with hn | hn
  · -- `n_x = 2K + 2`: through the code of `(2K + 2) × (2K + 3)` blocks
    obtain ⟨off, hoff, hoffc⟩ : ∃ off, t = c.1.val + off ∧
        ((off = 0 ∧ c.1.val ≤ K) ∨ (off = 1 ∧ K + 1 ≤ c.1.val)) := by
      rcases hcases with h | h | h
      · exact ⟨0, by omega, Or.inl ⟨rfl, by omega⟩⟩
      · exact ⟨1, by omega, Or.inr ⟨rfl, by omega⟩⟩
      · omega
    let ιA : S3Geom.Emb (fam.geom (2 * K + 2) (2 * K + 3) (by omega) (by omega))
        (fam.geom nx ny (by omega) (by omega)) :=
      ⟨0, c.2.val - (K + 1), rfl, rfl, by show 2 * K + 2 + 0 ≤ nx; omega,
        by show 2 * K + 3 + (c.2.val - (K + 1)) ≤ ny; omega⟩
    let ιB : S3Geom.Emb (fam.geom (2 * K + 2) (2 * K + 3) (by omega) (by omega))
        (fam.geom (2 * K + 3) (2 * K + 3) (by omega) (by omega)) :=
      ⟨off, 0, rfl, rfl, by show 2 * K + 2 + off ≤ 2 * K + 3; omega, by show 2 * K + 3 + 0 ≤ 2 * K + 3; omega⟩
    let c0 : (fam.geom (2 * K + 2) (2 * K + 3) (by omega) (by omega)).Block :=
      (⟨c.1.val, by show c.1.val < 2 * K + 2; omega⟩, ⟨K + 1, by show K + 1 < 2 * K + 3; omega⟩)
    have hA : ιA.B c0 = c := Prod.ext (Fin.ext (show c.1.val + 0 = c.1.val by omega))
      (Fin.ext (show K + 1 + (c.2.val - (K + 1)) = c.2.val by omega))
    have hB : ιB.B c0 = fam.refBlockK K (refColK K nx c.1.val) :=
      Prod.ext (Fin.ext (show c.1.val + off = (refColK K nx c.1.val).val by omega)) (Fin.ext rfl)
    have e1 := fam.prob_bad_emb hcov q hK1 hRK _ _ _ _ ιA c0
      (le_refl _) (show K + 1 + K + 2 ≤ 2 * K + 3 by omega) (Or.inl rfl)
      (Or.inl (show 2 * K + 2 + 0 = nx by omega))
    have e2 := fam.prob_bad_emb hcov q hK1 hRK _ _ _ _ ιB c0
      (le_refl _) (show K + 1 + K + 2 ≤ 2 * K + 3 by omega) (show off = 0 ∨ K + 1 ≤ c.1.val by omega)
      (show 2 * K + 2 + off = 2 * K + 3 ∨ c.1.val + K + 2 ≤ 2 * K + 2 by omega)
    rw [hA] at e1
    rw [hB] at e2
    exact e1.trans e2.symm
  · -- `n_x ≥ 2K + 3`: the reference code embeds into the code
    have ht_le : t ≤ c.1.val := by rcases hcases with h | h | h <;> omega
    have htN : t ≤ 2 * K + 2 := by have := (refColK K nx c.1.val).isLt; omega
    let ι : S3Geom.Emb (fam.geom (2 * K + 3) (2 * K + 3) (by omega) (by omega))
        (fam.geom nx ny (by omega) (by omega)) :=
      ⟨c.1.val - t, c.2.val - (K + 1), rfl, rfl,
        by show 2 * K + 3 + (c.1.val - t) ≤ nx; rcases hcases with h | h | h <;> omega,
        by show 2 * K + 3 + (c.2.val - (K + 1)) ≤ ny; omega⟩
    have hB : ι.B (fam.refBlockK K (refColK K nx c.1.val)) = c := by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · show (refColK K nx c.1.val).val + (c.1.val - t) = c.1.val
        omega
      · show K + 1 + (c.2.val - (K + 1)) = c.2.val
        omega
    have e := fam.prob_bad_emb hcov q hK1 hRK _ _ _ _ ι
      (fam.refBlockK K (refColK K nx c.1.val)) (show K + 1 ≤ K + 1 from le_refl _)
      (show K + 1 + K + 2 ≤ 2 * K + 3 by omega)
      (show c.1.val - t = 0 ∨ K + 1 ≤ (refColK K nx c.1.val).val by rcases hcases with h | h | h <;> omega)
      (show 2 * K + 3 + (c.1.val - t) = nx ∨ (refColK K nx c.1.val).val + K + 2 ≤ 2 * K + 3 by
        rcases hcases with h | h | h <;> omega)
    rw [hB] at e
    exact e

end S3Fam

end QECML
