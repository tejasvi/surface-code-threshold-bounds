import QECML.TwoD.T2ColTab

/-!
# Type-dependent levels: kernel checks of the row sums

The jump-then-family transfer `K' = J F` of the type-dependent chain at `κ = 3`, by columns. A jump from an exit column
`z` to a landing column `x` weighs at most `Jq(|x - z|) = q^|x - z| c(|x - z|)` summed over the landing rows
(`q = qUpE329`; `c = tot` for `|x - z| ≥ 12`, `c = tY` below, where the landing rows have `|dy| ≥ 12`) or
`Jf(u) = q^u tot` (exempt jumps). The landing column then pays `h(n, x) = ε(x) F(class x)`, `F = W2 PB + RB`
(`hNatTE`, `· 10⁻³⁶`). Natural-number forms (`· 10⁻¹²` for the landing bounds):

* `jq_le_TE`, `jf_le_TE`: the packed tables `JQ`, `JFQ` bound `Jq`, `Jf` for `u < 70` (rational checks).
* `rowK1_TE`, `rowK1f_TE`: every exit column of every code with fewer than 60 columns.
* `rowK2L_TE`, `rowK2R_TE`, `rowK2fL_TE`, `rowK2fR_TE`: the near-edge inequality of one side at exit distances
  `d ≤ 40` (wide codes).
* `rowK3L_TE`, `rowK3R_TE`: the tail bracket (exit distances `d ≥ 41`).
-/

open Finset

namespace QECML

namespace S3Geom

/-- The landing column bound `⌈10¹² Jq(u)⌉`, `u < 70`. -/
def pkJQTE : ℕ := 0xa33b73670a800000a83410afbae00000ad536fb54d300000b29abea105d00000b80b34cfe9f00000bda6131a7d500000c36ca41eb0600000c9603c8c0db00000cf823b723a400000d5d40a91d9200000dc571eafe6000000e30cf7eb99a00000e9f72216ebe00000f1173511c7c00000f86ed52806800000ffffb3724790000107cb8e39bb3000010fd4315ef7900001181b76c3ef30000120a346b921d00001296d986e20100001327c72657d0000013bd1eaec471000014570289524a000014f5962b730800001598fe1f0b3400001641600add7f000016eee2bb37ad000017a1ae2ae32a00001859eb8c5b4500001917c5534b4c000019db673e56a000001aa4fe612d0b00001b74b92eedb300001c4ac784daff00001d275ab561f400001e0aa593778500001ef4dc7e4e8800001fe6356d68ef000020dee7fd071b000021df2d7af81e000022e740f3cde6000023f75f4078560000250fc7144a7500002630b90b6ce80000275a77b9c1160000288d47ba3851000029c96fbea2a500002b0f389ff8dd00002c5eed6f258c00002db8db8650eb00002f1d529ab39e0000308ca4cef45f0000320726c614e30000338d2fb6f2480000351f19805d8c000036bd40bdd0b30000386804dcc56000002d57dabc1aea00002eb95d8b8d6400003025a472bb7c0000319d0361169f0000331fd0d473b1000034ae65ecf8e5000036491e81a6f1000037f059358260000039a4778d61e100003b65de06669100003d34f42d237700003f1224b5798c

/-- The exempt landing column bound `⌈10¹² Jf(u)⌉`, `u < 70`. -/
def pkJFQTE : ℕ := 0xa33b73670a800000a83410afbae00000ad536fb54d300000b29abea105d00000b80b34cfe9f00000bda6131a7d500000c36ca41eb0600000c9603c8c0db00000cf823b723a400000d5d40a91d9200000dc571eafe6000000e30cf7eb99a00000e9f72216ebe00000f1173511c7c00000f86ed52806800000ffffb3724790000107cb8e39bb3000010fd4315ef7900001181b76c3ef30000120a346b921d00001296d986e20100001327c72657d0000013bd1eaec471000014570289524a000014f5962b730800001598fe1f0b3400001641600add7f000016eee2bb37ad000017a1ae2ae32a00001859eb8c5b4500001917c5534b4c000019db673e56a000001aa4fe612d0b00001b74b92eedb300001c4ac784daff00001d275ab561f400001e0aa593778500001ef4dc7e4e8800001fe6356d68ef000020dee7fd071b000021df2d7af81e000022e740f3cde6000023f75f4078560000250fc7144a7500002630b90b6ce80000275a77b9c1160000288d47ba3851000029c96fbea2a500002b0f389ff8dd00002c5eed6f258c00002db8db8650eb00002f1d529ab39e0000308ca4cef45f0000320726c614e30000338d2fb6f2480000351f19805d8c000036bd40bdd0b30000386804dcc56000003a1fc832b1c100003be4f013b0f500003db7e4e9dc0e00003f99124d592100004188e71d25de00004387d598a37f000045965379e9d2000047b4da10e78e000049e3e65f561900004c23f935874300004e759750138a000050d949766fca

/-- Lower bounds `· 10⁻¹²` of the landing bounds `JbdE329`, `JFbdE329` and of the half bounds `Σ_{u ≥ 0} Jq(u)`,
`Σ_{u ≥ 0} Jf(u)`. -/
def JLTE : ℕ := 5546375516891656

def JFLTE : ℕ := 5926736031575776

def JHLTE : ℕ := 2807861337362890

def JHFLTE : ℕ := 3007815101099860

/-- The landing totals over the rows: all rows, and the rows with `|dy| ≥ 12`. -/
def totQTE : ℚ := 1 / (1 - qpUpE329) + qmUpE329 / (1 - qmUpE329)

def tYQTE : ℚ := qpUpE329 ^ 12 / (1 - qpUpE329) + qmUpE329 ^ 12 / (1 - qmUpE329)

/-- The column value `h(n, x) · 10³⁶` of a landing column. -/
def hNatTE (n x : ℕ) : ℕ := epsTE x (n - 1 - x) * rB2TE (nixTE x (n - 1 - x))

/-- The bulk column value `h_B · 10³⁶`. -/
def hBNTE : ℕ := 329 * rB2TE (nixTE 30 30)

/-- The positive parts of the one-sided excesses `(h - h_B)⁺ · 10³⁶` at distance `a < 30` from the left and the
right side. -/
def dLNTE (a : ℕ) : ℕ := epsTE a 30 * rB2TE (nixTE a 30) - hBNTE

def dRNTE (b : ℕ) : ℕ := epsTE 30 b * rB2TE (nixTE 30 b) - hBNTE

theorem jq_le_TE : ∀ u : ℕ, u < 70 →
    qUpE329 ^ u * (if 12 ≤ u then totQTE else tYQTE) ≤ (lkTE pkJQTE u : ℚ) / 1000000000000 := by
  decide +kernel

theorem jf_le_TE : ∀ u : ℕ, u < 70 → qUpE329 ^ u * totQTE ≤ (lkTE pkJFQTE u : ℚ) / 1000000000000 := by
  decide +kernel

theorem jbd_lowQ_TE : (JLTE : ℚ) / 1000000000000 ≤
    2 * (qUpE329 ^ 12 / (1 - qUpE329)) * totQTE +
      (∑ k ∈ Finset.range 12, qUpE329 ^ k + ∑ k ∈ Finset.Icc 1 11, qUpE329 ^ k) * tYQTE := by
  decide +kernel

theorem jfbd_lowQ_TE : (JFLTE : ℚ) / 1000000000000 ≤ (1 + qUpE329) / (1 - qUpE329) * totQTE := by
  decide +kernel

theorem jhalf_lowQ_TE : (JHLTE : ℚ) / 1000000000000 ≤
    (∑ k ∈ Finset.range 12, qUpE329 ^ k) * tYQTE + qUpE329 ^ 12 * totQTE / (1 - qUpE329) := by
  decide +kernel

theorem jhalff_lowQ_TE : (JHFLTE : ℚ) / 1000000000000 ≤ totQTE / (1 - qUpE329) := by
  decide +kernel

theorem rowK1_TE : ∀ n : ℕ, n < 60 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, lkTE pkJQTE (x - z + (z - x)) * hNatTE n x ≤ hBNTE * JLTE := by
  decide +kernel

theorem rowK1f_TE : ∀ n : ℕ, n < 60 → ∀ z : ℕ, z < n →
    ∑ x ∈ range n, lkTE pkJFQTE (x - z + (z - x)) * hNatTE n x ≤ hBNTE * JFLTE := by
  decide +kernel

theorem rowK2L_TE : ∀ d : ℕ, d < 41 →
    hBNTE * ∑ u ∈ range (d + 1), lkTE pkJQTE u + ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dLNTE a ≤
      hBNTE * JHLTE := by
  decide +kernel

theorem rowK2R_TE : ∀ d : ℕ, d < 41 →
    hBNTE * ∑ u ∈ range (d + 1), lkTE pkJQTE u + ∑ a ∈ range 30, lkTE pkJQTE (a - d + (d - a)) * dRNTE a ≤
      hBNTE * JHLTE := by
  decide +kernel

theorem rowK2fL_TE : ∀ d : ℕ, d < 41 →
    hBNTE * ∑ u ∈ range (d + 1), lkTE pkJFQTE u + ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dLNTE a ≤
      hBNTE * JHFLTE := by
  decide +kernel

theorem rowK2fR_TE : ∀ d : ℕ, d < 41 →
    hBNTE * ∑ u ∈ range (d + 1), lkTE pkJFQTE u + ∑ a ∈ range 30, lkTE pkJFQTE (a - d + (d - a)) * dRNTE a ≤
      hBNTE * JHFLTE := by
  decide +kernel

theorem rowK3L_TE : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * ((dLNTE a : ℚ) / 1000000000000000000000000000000000000) ≤
    ((hBNTE : ℚ) / 1000000000000000000000000000000000000) * (qUpE329 ^ 30 / (1 - qUpE329)) := by
  decide +kernel

theorem rowK3R_TE : ∑ a ∈ range 30, qUpE329 ^ (29 - a) * ((dRNTE a : ℚ) / 1000000000000000000000000000000000000) ≤
    ((hBNTE : ℚ) / 1000000000000000000000000000000000000) * (qUpE329 ^ 30 / (1 - qUpE329)) := by
  decide +kernel

end S3Geom

end QECML
