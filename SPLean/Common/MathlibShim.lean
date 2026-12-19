/-
The few pieces of Mathlib syntax that Yolo's Iris-Lean files use, so this package builds without
Mathlib.  Added for this package; not part of the Yolo artifact.

`Type*`/`Sort*` and `mkFreshLevelName`/`mkFreshLevelParam` are copied from Mathlib
(Mathlib/Tactic/TypeStar.lean, Copyright (c) 2023 Kyle Miller; authors Kyle Miller, Thomas R.
Murrills), and `lemma` from Mathlib (Mathlib/Tactic/Lemma.lean, Copyright (c) 2021 Mario Carneiro;
authors Mario Carneiro, Kyle Miller).  Mathlib is released under the Apache License 2.0
(see LICENSES/Apache-2.0.txt).  Changes: module-system keywords and doc options removed; the
names are put in the `YoloShim` namespace where they could clash.
The `ℕ` notation is Mathlib's (Mathlib/Data/Nat/Notation.lean).  `linter.unusedTactic` is
registered as an inert option (in Mathlib it switches a linter), so `set_option` lines still work.
-/
import Lean

open Lean Elab Term

namespace YoloShim

partial def mkFreshLevelName (usedLevelNames : List Name) (namePrefix : Name := `u) : Name :=
  go 1
where
  go n : Name :=
    let u := namePrefix.appendIndexAfter n
    if usedLevelNames.contains u then go (n+1) else u

def mkFreshLevelParam (namePrefix : Name := `u)
    (insert : List Name → Name → List Name := (·.cons)) : TermElabM Level := do
  let levelNames ← getLevelNames
  let u := mkFreshLevelName levelNames namePrefix
  setLevelNames <| insert levelNames u
  return mkLevelParam u

/-- `Sort*`: `Sort u` with a fresh universe parameter `u`. -/
elab "Sort*" : term => return .sort <| ← mkFreshLevelParam
/-- `Type*`: `Type u` with a fresh universe parameter `u`. -/
elab "Type*" : term => return .sort <| .succ <| ← mkFreshLevelParam

/-- `lemma` means the same as `theorem`. -/
syntax (name := lemma) (priority := default + 1) declModifiers
  group("lemma " declId ppIndent(declSig) declVal) : command

@[macro «lemma»] def expandLemma : Macro := fun stx =>
  let stx := stx.modifyArg 1 fun stx =>
    let stx := stx.modifyArg 0 (mkAtomFrom · "theorem" (canonical := true))
    stx.setKind ``Parser.Command.theorem
  pure <| stx.setKind ``Parser.Command.declaration

end YoloShim

notation "ℕ" => Nat

register_option linter.unusedTactic : Bool := {
  defValue := true
  descr := "inert here (Mathlib's unused-tactic linter is not loaded)"
}
