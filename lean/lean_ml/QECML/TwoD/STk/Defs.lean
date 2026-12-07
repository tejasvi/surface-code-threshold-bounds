/-!
# Stacked T2*: natural-number checkers of the class tables

Kernel-evaluated loops (`Nat.rec`) for the one-move inequalities of the stacked T2* tables (type-dependent levels on
the tracked T2 bound). A column at distances `a`, `b` from the two sides of the code has the level numerator
`epsN a b` (`· 10⁻⁶`: `1738` in the three columns at each side, `362` in the bulk), the value class `vix a b` (distances
capped at `50`) and the step class `six a b` (capped at `60`); untracked checks run over the check classes (capped at
`71`). Displacements `u` of the tracking box `|u|∞ ≤ 11` have the index `i · 23 + j` with `u = (i - 11, j - 11)`;
offsets `v = (p - 10, q - 10)` with `p, q < 21` cover the square of `offBox 6 10`. Tables are packed 64 bits per entry
(`lk`), 128 bits for `lk2`; a tracked table of one value class keeps a salt in field `0` and the entry of displacement
index `k` in field `k + 1`. This module imports nothing, so the kernel checks that use it load no Mathlib. Scales:
levels `10⁶`, witness and after-mark values `10¹²`, tilt bounds `10¹²`, step-state and root values `10¹²`.

* `tW`, `chkTW`: the walk values `W(u, c)` against the walk steps (the neighbour's value at `u + v`, its `W0` outside the
  box) and the link term `lx` of the step class, at all 529 displacements.
* `tQ`, `chkTQ`: the step-state values `Q(u, c)` against the mark (`W(u, c) · PA(c)`), the tilted steps (the neighbour's
  `Q` at `u + v`, its `Qfar` outside the box) and the link term `l1` of the step class, at all 529 displacements.
* `chkAB`: the root value `αB(c)` against the mark at the root, the tilted steps from the root and the leaves.
* `sumC`, `chkU`: one-move column sums at a check class, and the untracked inequalities (excursions, `W0`, after-mark
  values, `Qfar`, the link tables).
* `chkLe`: the tracked tables of a value class are at most its far values `W0`, `Qfar`.
-/

namespace QECML

namespace STk

/-- Field `k` of a table packed 64 bits per entry. -/
def lk (T k : Nat) : Nat := (T >>> (64 * k)) % 18446744073709551616

/-- Field `k` of a table packed 128 bits per entry. -/
def lk2 (T k : Nat) : Nat := (T >>> (128 * k)) % 340282366920938463463374607431768211456

/-- `min a k` as a kernel-friendly branch. -/
def mn (a k : Nat) : Nat := cond (Nat.ble a k) a k

/-- The level numerator (`· 10⁻⁶`) of a column at distances `a`, `b` from the two sides. -/
def epsN (a b : Nat) : Nat := cond (Nat.blt a 3 || Nat.blt b 3) 1738 362

/-- The value class index of a column at distances `a`, `b` from the two sides. -/
def vix (a b : Nat) : Nat := mn a 50 * 51 + mn b 50

/-- The step class index of a column at distances `a`, `b` from the two sides. -/
def six (a b : Nat) : Nat := mn a 60 * 61 + mn b 60

/-- `Σ_{k < n} f k` as a recursor loop. -/
noncomputable def sumR (f : Nat → Nat) (n : Nat) : Nat := @Nat.rec (fun _ => Nat) 0 (fun k acc => acc + f k) n

/-- `f k = true` for all `k < n`, as a recursor loop. -/
noncomputable def allR (f : Nat → Bool) (n : Nat) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun k acc => acc && f k) n

/-- The offset `(p - 10, q - 10)` lies in `offBox 6 10`. -/
def inB0 (p q : Nat) : Bool := !(Nat.ble 5 p && Nat.ble p 15 && Nat.ble 5 q && Nat.ble q 15)

/-- The column offset `p - 10` stays in the code from a column at distances `a`, `b` from the sides. -/
def inCode (a b p : Nat) : Bool := Nat.ble 10 (a + p) && Nat.ble p (b + 10)

/-- The coordinate `i - 11 + (p - 10)` lies in `[-11, 11]`. -/
def inBox (i p : Nat) : Bool := Nat.ble 10 (i + p) && Nat.ble (i + p) 32

/-- **The walk term** at step class `(a, b)`, displacement `(i, j)` and offset `(p, q)`: the neighbour's level times its
walk value at `u + v` (inside the box) or its `W0` (outside); `0` off `offBox 6 10` or outside the code. -/
def tW (tw w0 : Nat → Nat) (a b i j p q : Nat) : Nat :=
  cond (inB0 p q && inCode a b p)
    (epsN (a + p - 10) (b + 10 - p) *
      cond (inBox i p && inBox j q)
        (lk (tw (vix (a + p - 10) (b + 10 - p))) ((i + p - 10) * 23 + (j + q - 10) + 1))
        (w0 (vix (a + p - 10) (b + 10 - p))))
    0

/-- The walk steps from displacement `(i, j)` at step class `(a, b)`. -/
noncomputable def sumW (tw w0 : Nat → Nat) (a b i j : Nat) : Nat :=
  sumR (fun p => sumR (fun q => tW tw w0 a b i j p q) 21) 21

/-- **The walk check** at step class `(a, b)`: `Σ steps + lx ≤ 10⁶ W(u, c)` at all 529 displacements. -/
noncomputable def chkTW (tw w0 lx : Nat → Nat) (a b : Nat) : Bool :=
  allR (fun i => allR (fun j =>
    Nat.ble (sumW tw w0 a b i j + lx (six a b)) (1000000 * lk (tw (vix a b)) (i * 23 + j + 1))) 23) 23

/-- **The tilted step term** at step class `(a, b)`, displacement `(i, j)` and offset `(p, q)`: the neighbour's level
times the tilt bound `tn` of the offset times its step-state value at `u + v` (inside the box) or its `Qfar` (outside);
`0` off `offBox 6 10` or outside the code. -/
def tQ (tq qf : Nat → Nat) (tn : Nat) (a b i j p q : Nat) : Nat :=
  cond (inB0 p q && inCode a b p)
    (epsN (a + p - 10) (b + 10 - p) * lk tn (p * 21 + q) *
      cond (inBox i p && inBox j q)
        (lk (tq (vix (a + p - 10) (b + 10 - p))) ((i + p - 10) * 23 + (j + q - 10) + 1))
        (qf (vix (a + p - 10) (b + 10 - p))))
    0

/-- The tilted steps from displacement `(i, j)` at step class `(a, b)`. -/
noncomputable def sumQ (tq qf : Nat → Nat) (tn : Nat) (a b i j : Nat) : Nat :=
  sumR (fun p => sumR (fun q => tQ tq qf tn a b i j p q) 21) 21

/-- **The step-state check** at step class `(a, b)`: `10⁶ W(u, c) PA(c) + Σ tilted steps + l1 ≤ 10¹⁸ Q(u, c)` at all
529 displacements. -/
noncomputable def chkTQ (tw tq qf pa l1 : Nat → Nat) (tn : Nat) (a b : Nat) : Bool :=
  allR (fun i => allR (fun j =>
    Nat.ble (1000000 * lk (tw (vix a b)) (i * 23 + j + 1) * pa (vix a b) + sumQ tq qf tn a b i j + l1 (six a b))
      (1000000000000000000 * lk (tq (vix a b)) (i * 23 + j + 1))) 23) 23

/-- **One-move column sums** at a column at distances `a`, `b` from the sides: over the in-code column offsets
`dx = k - A`, `k < 2A + 1`, the coefficient `cf` (field `k`) times the neighbour's level times `v` at its class. -/
noncomputable def sumC (A cf : Nat) (v : Nat → Nat) (a b : Nat) : Nat :=
  sumR (fun k => cond (Nat.ble A (a + k) && Nat.ble k (b + A))
    (lk cf k * epsN (a + k - A) (b + A - k) * v (vix (a + k - A) (b + A - k))) 0) (2 * A + 1)

/-- **The root check** at step class `(a, b)`: `10¹² W(0, c) PB(c) + 10⁶ Σ tilted steps from the root + 10⁶ PC(c)
Σ leaf walk values + l1 · Σ leaf levels ≤ 10²⁴ αB(c)` (the root is the displacement `(11, 11)`). -/
noncomputable def chkAB (tw tq qf pb pc ab l1 : Nat → Nat) (tn n0 : Nat) (a b : Nat) : Bool :=
  Nat.ble (1000000000000 * lk (tw (vix a b)) 265 * pb (vix a b) + 1000000 * sumQ tq qf tn a b 11 11 +
      1000000 * pc (vix a b) * sumW tw (fun _ => 0) a b 11 11 + l1 (six a b) * sumC 10 n0 (fun _ => 1) a b)
    (1000000000000000000000000 * ab (vix a b))

/-- **The untracked checks** at check class `(a, b)`: the excursion values (`E1`–`E4`), the far walk values `W0`, the
after-mark values (`P1`–`P3`), the far step-state values `Qfar`, and the link tables `lx`, `l1` of the step class. -/
noncomputable def chkU (xb xa1 xa2 xc w0 pb pa pc qf ab lx l1 : Nat → Nat) (n0 n1 t0 t1 : Nat) (a b : Nat) : Bool :=
  let o := vix a b
  Nat.ble (sumC 10 n0 xa1 a b + sumC 10 n0 (fun _ => 1) a b * xc o) (1000000 * xb o) &&
  Nat.ble (sumC 10 n0 xa2 a b + sumC 21 n1 xb a b) (1000000 * xa1 o) &&
  Nat.ble (1000000000000000000 + sumC 10 n0 xa2 a b + sumC 21 n1 xb a b) (1000000 * xa2 o) &&
  Nat.ble (sumC 21 n1 xb a b) (1000000 * xc o) &&
  Nat.ble (1000000000000000000 + sumC 10 n0 w0 a b + sumC 21 n1 xb a b) (1000000 * w0 o) &&
  Nat.ble (sumC 10 t0 pa a b + 1000000000000 * sumC 10 n0 (fun _ => 1) a b * pc o) (1000000000000000000 * pb o) &&
  Nat.ble (1000000000000000000000000000000 + sumC 10 t0 pa a b + sumC 21 t1 pb a b) (1000000000000000000 * pa o) &&
  Nat.ble (1000000000000000000000000000000 + sumC 21 t1 pb a b) (1000000000000000000 * pc o) &&
  Nat.ble (1000000 * w0 o * pa o + sumC 10 t0 qf a b + l1 (six a b)) (1000000000000000000 * qf o) &&
  Nat.ble (sumC 21 n1 xb a b) (lx (six a b)) &&
  Nat.ble (sumC 21 t1 ab a b) (l1 (six a b))

/-- **The bound check** of value class `c`: its tracked tables are at most its far values, `W(u, c) ≤ W0(c)` and
`Q(u, c) ≤ Qfar(c)` at all 529 displacements. -/
noncomputable def chkLe (tw tq w0 qf : Nat → Nat) (c : Nat) : Bool :=
  allR (fun k => Nat.ble (lk (tw c) (k + 1)) (w0 c) && Nat.ble (lk (tq c) (k + 1)) (qf c)) 529

end STk

end QECML
