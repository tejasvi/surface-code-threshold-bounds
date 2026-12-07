import QECML
open Lean Elab Command

/-!
# The statements of the release that support no result of the paper

Run from the project root, after the library is built: `lake env lean scripts/ClosureT10.lean`. The script reads three
lists from `scripts/unused/`:
* `table10_plus.txt`: the set R of closure roots, the Lean names of Table 10 of the paper with its families written out
  and the results of `plus.txt`, which the paper proves in Lean without a row in Table 10; `extract_table10.py` writes
  this file from the paper source and, with `--check`, confirms it;
* `rootsA.txt`: the statements that the README of the Lean release of an earlier paper version names for its
  certificate (tags 100, 102 and 103 for the certificates at p = 0.100, 0.102 and 0.103), with those README sections
  quoted and their SHA-256 digests;
* `pattern.txt`: the name pattern of the listed theorems.

A release constant is a constant declared in a module whose name begins with `QECML`. The closure of a set of release
constants follows every constant used by the type or the value (proofs included) of a reached release constant, and the
constructors of an inductive type, the inductive type of a constructor and the types of a recursor's block. Constants of
other packages are not expanded; none of them imports `QECML`. A name of R resolves to every release constant whose name
ends with it. A release constant is unreachable when it lies outside the closure of R.

The listed theorems are the unreachable theorems whose last name component matches the pattern, together with the
unreachable roots of `rootsA.txt`; auxiliary constants (a name component beginning with `_`) are left out. A listed
theorem is in group A, tagged with every certificate whose roots' closure contains it, or else in group B.

Output lines: `ROOT` (the resolution of R), `ROOTA`, `COUNT`, `UNREACHABLE <kind> <module> <name>` for every unreachable
release constant, and `LISTED <group> <tags> <module> <name>`.
-/

def ctWords (p : String) : IO (List (List String)) := do
  let t ← IO.FS.readFile p
  let ls := (t.splitOn "\n").map fun l => (l.splitOn " ").filter fun w => !w.isEmpty
  return ls.filter fun ws => match ws with
    | [] => false
    | w :: _ => !w.startsWith "#"

partial def ctClose (env : Environment) (isR : Name → Bool) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then ctClose env isR rest seen else
    let seen := seen.insert n
    if !(isR n) then ctClose env isR rest seen else
    match env.find? n with
    | none => ctClose env isR rest seen
    | some ci =>
      let fromType := ci.type.getUsedConstants.toList
      let fromVal := match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants.toList
        | none => []
      let fromInd := match ci with
        | .inductInfo d => d.ctors
        | .ctorInfo d => [d.induct]
        | .recInfo d => d.all
        | _ => []
      ctClose env isR (fromType ++ fromVal ++ fromInd ++ rest) seen

def ctEndsWith (n s : Name) : Bool :=
  let a := n.components
  let b := s.components
  b.length ≤ a.length && a.drop (a.length - b.length) == b

def ctLast (n : Name) : String := match n with
  | .str _ s => s
  | _ => ""

def ctAux (n : Name) : Bool := n.components.any fun c => (ctLast c).startsWith "_"

def ctKind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

#eval show CommandElabM Unit from do
  let t10 ← ctWords "scripts/unused/table10_plus.txt"
  let ra ← ctWords "scripts/unused/rootsA.txt"
  let pt ← ctWords "scripts/unused/pattern.txt"
  let pat : List (String × String) := pt.filterMap fun ws => match ws with
    | [k, v] => some (k, v)
    | _ => none
  let matchesPat : Name → Bool := fun n =>
    let s := ctLast n
    pat.any fun (k, v) => if k == "prefix" then s.startsWith v else (s.splitOn v).length > 1
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let mut qm : Std.HashSet Nat := {}
  for i in [0:mods.size] do
    if (`QECML).isPrefixOf mods[i]! then qm := qm.insert i
  let isR : Name → Bool := fun n => match env.getModuleIdxFor? n with
    | some i => qm.contains i.toNat
    | none => false
  let modOf : Name → String := fun n => match env.getModuleIdxFor? n with
    | some i => toString mods[i.toNat]!
    | none => "?"
  let mut rel : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.toList do
    if isR n then rel := rel.push (n, ci)
  let mut roots : Array Name := #[]
  let mut nRes : Nat := 0
  for ws in t10 do
    let s := ws.head!
    let hits := rel.filter fun (n, _) => ctEndsWith n s.toName
    if hits.isEmpty then
      logInfo m!"ROOT {s} -> not in this environment"
    else
      nRes := nRes + 1
      for (n, _) in hits do
        roots := roots.push n
        logInfo m!"ROOT {s} -> {n}"
  let cl := ctClose env isR roots.toList {}
  let nIn : Nat := (rel.filter fun (n, _) => cl.contains n).size
  logInfo m!"COUNT release modules {qm.size}, release constants {rel.size}"
  logInfo m!"COUNT root names {t10.length}, resolved {nRes}, root constants {roots.size}"
  logInfo m!"COUNT closure of R {nIn}, unreachable {rel.size - nIn}"
  let mut rA : Array (String × Name) := #[]
  for ws in ra do
    match ws with
    | [tag, k, s] =>
      let hits := if k == "prefix" then (rel.filter fun (n, _) => n.toString.startsWith s && !ctAux n)
        else (rel.filter fun (n, _) => n == s.toName)
      if hits.isEmpty then logInfo m!"ROOTA {tag} {k} {s} -> not in this environment"
      for (n, ci) in hits do
        rA := rA.push (tag, n)
        logInfo m!"ROOTA {tag} {k} {s} -> {n} ({ctKind ci}, {if cl.contains n then "in the closure of R" else "unreachable"})"
    | _ => logInfo m!"ROOTA bad line {ws}"
  let clA : List (String × NameSet) := ["100", "102", "103"].map fun tag =>
    (tag, ctClose env isR ((rA.filter fun (t, _) => t == tag).map (·.2)).toList {})
  let rootSet : NameSet := rA.foldl (fun s (_, n) => s.insert n) {}
  let mut kinds : Std.HashMap String Nat := {}
  let mut unr : Array String := #[]
  let mut listed : Array String := #[]
  let mut nA : Nat := 0
  let mut nB : Nat := 0
  let mut nPat : Nat := 0
  let mut nRootOnly : Nat := 0
  for (n, ci) in rel do
    if !cl.contains n then
      let k := ctKind ci
      kinds := kinds.insert k (kinds.getD k 0 + 1)
      unr := unr.push s!"UNREACHABLE {k} {modOf n} {n}"
      let byPat := k == "thm" && matchesPat n && !ctAux n
      let byRoot := rootSet.contains n && !ctAux n
      if byPat || byRoot then
        if byPat then nPat := nPat + 1 else nRootOnly := nRootOnly + 1
        let tags := (clA.filter fun (_, c) => c.contains n).map (·.1)
        if tags.isEmpty then
          nB := nB + 1
          listed := listed.push s!"LISTED B - {modOf n} {n}"
        else
          nA := nA + 1
          listed := listed.push s!"LISTED A {String.intercalate "+" tags} {modOf n} {n}"
  logInfo m!"COUNT unreachable by kind {kinds.toList}"
  logInfo m!"COUNT listed {listed.size} (by the pattern {nPat}, as roots only {nRootOnly}): group A {nA}, group B {nB}"
  for l in unr.qsort (· < ·) do logInfo m!"{l}"
  for l in listed.qsort (· < ·) do logInfo m!"{l}"
