import QECML.TwoD.T2ColTab

/-!
# Type-dependent levels: kernel checks of the after-mark and before-mark tables

The one-move inequalities of the class tables of `QECML.TwoD.T2ColTab` at every check class `(a, b) ∈ [0, 51]²`, in
natural numbers (levels `· 10⁻⁶`, values `· 10⁻¹⁵`, tilted coefficients `· 10⁻¹²`).
-/

namespace QECML

namespace S3Geom

theorem chkPBTE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfT0TE (lkTE tabPATE) a b 21 +
      1000000000000 * sumLpTE 10 cfN0TE (fun _ => 1) a b 21 * lkTE tabPCTE (nixTE a b) ≤
      1000000000000000000 * lkTE tabPBTE (nixTE a b) := by
  decide +kernel

theorem chkPATE : ∀ a < 52, ∀ b < 52,
    1000000000000000000000000000000000 + sumLpTE 10 cfT0TE (lkTE tabPATE) a b 21 +
      sumLpTE 21 cfT1TE (lkTE tabPBTE) a b 43 ≤ 1000000000000000000 * lkTE tabPATE (nixTE a b) := by
  decide +kernel

theorem chkPCTE : ∀ a < 52, ∀ b < 52,
    1000000000000000000000000000000000 + sumLpTE 21 cfT1TE (lkTE tabPBTE) a b 43 ≤
      1000000000000000000 * lkTE tabPCTE (nixTE a b) := by
  decide +kernel

theorem chkRBTE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfT0TE rA1TE a b 21 + 1000000000000 * sumLpTE 10 cfN0TE (lkTE tabW1TE) a b 21 * lkTE tabPCTE (nixTE a b) +
      1000000000000000000000000000 * sumLpTE 10 cfN0TE (fun _ => 1) a b 21 * lkTE tabRCTE (nixTE a b) ≤
      1000000000000000000000000000000000 * lkTE tabRBTE (nixTE a b) := by
  decide +kernel

theorem chkRATE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfT0TE rA0TE a b 21 + sumLpTE 21 cfT1TE rB2TE a b 43 ≤
      1000000000000000000000000000000000 * lkTE tabRATE (nixTE a b) := by
  decide +kernel

theorem chkRCTE : ∀ a < 52, ∀ b < 52,
    sumLpTE 21 cfT1TE rB2TE a b 43 ≤ 1000000000000000000000000000000000 * lkTE tabRCTE (nixTE a b) := by
  decide +kernel

end S3Geom

end QECML
