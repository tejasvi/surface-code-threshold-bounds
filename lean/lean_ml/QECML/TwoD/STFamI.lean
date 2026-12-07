import QECML.TwoD.STFam5
import QECML.TwoD.STk.All

/-!
# Stacked T2*: the family bound with the kernel-checked tables

The packed tracked tables `twST`, `tqST` of `QECML.TwoD.STk.Look` and the untracked tables of `QECML.TwoD.STk.Tab`
pass every kernel check (`QECML.TwoD.STk.All`), so the stacked T2* family bound holds on every code with `D = 6`:
the family keys from any root `r0` weigh at most `FcST G r0`, each counted block at its own level
`epsB G (869/181) 3.62e-4`.
-/

namespace QECML

namespace S3Geom

variable {G : S3Geom}

/-- The kernel's tracked checks of the packed tables. -/
theorem KT_ST : KT STk.twST STk.tqST := ⟨STk.allTW, STk.allTQ, STk.allAB, STk.allLe⟩

/-- **The stacked T2* family bound** on every code with `D = 6`. -/
theorem famBST_I (hD : G.D = 6) : FamBST G (epsB G (869/181) 3.62e-4) (FcST G) :=
  famBST_ST hD STk.allU KT_ST

end S3Geom

end QECML
