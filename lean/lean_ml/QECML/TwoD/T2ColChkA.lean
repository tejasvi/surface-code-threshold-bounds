import QECML.TwoD.T2ColTab

/-!
# Type-dependent levels: kernel checks of the excursion and witness tables

The one-move inequalities of the class tables of `QECML.TwoD.T2ColTab` at every check class `(a, b) ∈ [0, 51]²`, in
natural numbers (levels `· 10⁻⁶`, values `· 10⁻¹⁵`, tilted coefficients `· 10⁻¹²`).
-/

namespace QECML

namespace S3Geom

theorem chkXBTE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfN0TE (lkTE tabXA1TE) a b 21 + sumLpTE 10 cfN0TE (fun _ => 1) a b 21 * lkTE tabXCTE (nixTE a b) ≤
      1000000 * lkTE tabXBTE (nixTE a b) := by
  decide +kernel

theorem chkXA1TE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfN0TE (lkTE tabXA2TE) a b 21 + sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤
      1000000 * lkTE tabXA1TE (nixTE a b) := by
  decide +kernel

theorem chkXA2TE : ∀ a < 52, ∀ b < 52,
    1000000000000000000000 + sumLpTE 10 cfN0TE (lkTE tabXA2TE) a b 21 + sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤
      1000000 * lkTE tabXA2TE (nixTE a b) := by
  decide +kernel

theorem chkXCTE : ∀ a < 52, ∀ b < 52,
    sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤ 1000000 * lkTE tabXCTE (nixTE a b) := by
  decide +kernel

theorem chkW0TE : ∀ a < 52, ∀ b < 52,
    1000000000000000000000 + sumLpTE 10 cfN0TE (lkTE tabW0TE) a b 21 + sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤
      1000000 * lkTE tabW0TE (nixTE a b) := by
  decide +kernel

theorem chkW1TE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfN0TE (lkTE tabW0TE) a b 21 + sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤
      1000000 * lkTE tabW1TE (nixTE a b) := by
  decide +kernel

theorem chkW2TE : ∀ a < 52, ∀ b < 52,
    sumLpTE 10 cfN0TE (lkTE tabW1TE) a b 21 + sumLpTE 21 cfN1TE (lkTE tabXBTE) a b 43 ≤
      1000000 * lkTE tabW2TE (nixTE a b) := by
  decide +kernel

end S3Geom

end QECML
