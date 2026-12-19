import SPLean.Bench.Harness

/-!
`yolo_raw`: Yolo's untrusted search, followed by a *certificate compiler* instead of tactic replay.

Yolo's search (`hMain`) records a tactic script (`Array Syntax`).  For the `∗`/`emp` fragment each
script entry names one reconstruction lemma (plus an index), so the script is a certificate: it
determines the whole proof.  `compileScript` tracks Yolo's six-list state symbolically (lists of
atom indices; no `Expr`, no unifier, no type classes, no `simp`) and prints one fully explicit
raw term that applies the same lemmas the replay would apply.  What the replay establishes with
`simp only [List.eraseIdx]`/`rfl`/`sep_norm`, the raw term leaves to the kernel's definitional
equality.

The text is a closed `fun (P) (bi) (aff) (a0 … ak : P) [res] => …`; atoms are abstracted as
variables, so the text does not depend on what the atoms are.  After `RawTerm.parse` the lambda is
beta-applied to the actual `PROP`, instances and atom expressions.

Supported steps: `acc_other_left`, `emp_left`, `process_cancel_right_ j`, `keep_right`,
`emp_right`, `final_left_right`.  Wands, quantifiers and non-right-nested `∗` are rejected.
-/

open Lean Elab Tactic Meta

namespace YoloBench

inductive Step where
  | acc | empL | cancel (j : Nat) | keep | empR | final
  deriving Repr, Inhabited

partial def collectSyn (stx : Syntax) (acc : Array Name × Array Nat) : Array Name × Array Nat :=
  match stx with
  | .ident _ _ n _ => (acc.1.push n.eraseMacroScopes, acc.2)
  | .node _ k args =>
    if k == numLitKind then (acc.1, acc.2.push (stx.isNatLit?.getD 0))
    else args.foldl (fun a s => collectSyn s a) acc
  | _ => acc

def parseStep (stx : Syntax) : Except String Step :=
  let (names, nums) := collectSyn stx (#[], #[])
  match names[0]? with
  | some `acc_other_left => .ok .acc
  | some `emp_left => .ok .empL
  | some `process_cancel_right_ => .ok (.cancel nums[0]!)
  | some `keep_right => .ok .keep
  | some `emp_right => .ok .empR
  | some `final_left_right => .ok .final
  | some n => .error s!"unsupported script step `{n}`"
  | none => .error s!"unsupported script step {stx}"

partial def flattenSep (e : Expr) (acc : Array Expr) : Array Expr :=
  match_expr e with
  | Iris.BI.BIBase.sep _ _ a b => flattenSep b (flattenSep a acc)
  | _ => acc.push e

partial def isRightNested (e : Expr) : Bool :=
  match_expr e with
  | Iris.BI.BIBase.sep _ _ a b => !(a.isAppOfArity ``Iris.BI.BIBase.sep 4) && isRightNested b
  | _ => true

partial def levelToRaw : Level → String
  | .zero => "0"
  | .succ l => s!"(succ {levelToRaw l})"
  | .max a b => s!"(max {levelToRaw a} {levelToRaw b})"
  | .imax a b => s!"(imax {levelToRaw a} {levelToRaw b})"
  | .param n => toString n
  | .mvar _ => "?"

/-- Emitter state: hash-consed cons cells and state propositions, each bound by one `raw_let`. -/
structure Em where
  defs : Array String := #[]
  cells : Array (Nat × Nat) := #[(0, 0)]            -- id ↦ (atom, tail); id 0 = nil
  cellIdx : Std.HashMap (Nat × Nat) Nat := ∅
  sides : Std.HashMap (Nat × Nat) Nat := ∅          -- (list₁, list₂) ↦ id of `ys l₁ ∗ E ∗ ys l₂`
  nSides : Nat := 0

abbrev EmM := StateM Em

def cons (a tl : Nat) : EmM Nat := do
  let s ← get
  if let some i := s.cellIdx[(a, tl)]? then return i
  let i := s.cells.size
  set { s with cells := s.cells.push (a, tl), cellIdx := s.cellIdx.insert (a, tl) i,
               defs := s.defs.push s!"raw_let $L{i} := ($cons a{a} $L{tl});" }
  return i

def ofArray (xs : Array Nat) : EmM Nat := xs.foldrM (fun a tl => cons a tl) 0

def head! (l : Nat) : EmM (Nat × Nat) := return (← get).cells[l]!

/-- `l.eraseIdx j`, rebuilding the first `j` cells. -/
def erase (l j : Nat) : EmM Nat := do
  let mut pre := #[]; let mut cur := l
  for _ in [0:j] do
    let (a, tl) ← head! cur
    pre := pre.push a; cur := tl
  let (_, tl) ← head! cur
  pre.foldrM (fun a t => cons a t) tl

/-- name of `ys l₁ ∗ (E ∗ ys l₂)` -/
def side (l₁ l₂ : Nat) : EmM String := do
  let s ← get
  if let some i := s.sides[(l₁, l₂)]? then return s!"$S{i}"
  let i := s.nSides
  set { s with nSides := i + 1, sides := s.sides.insert (l₁, l₂) i,
               defs := s.defs.push s!"raw_let $S{i} := ($sep ($ys $L{l₁}) ($sep $E ($ys $L{l₂})));" }
  return s!"$S{i}"

partial def listInline (lvl : String) (l : Nat) : EmM String := do
  if l == 0 then return s!"(@List.nil.\{{lvl}} P)"
  let (a, tl) ← head! l
  return s!"(@List.cons.\{{lvl}} P a{a} {← listInline lvl tl})"

structure Compiled where
  text : String
  hla : Array Nat     -- residual atoms (indices), empty if the goal is closed
  hra : Array Nat
  hasRes : Bool

partial def toArr (l : Nat) (acc : Array Nat := #[]) : EmM (Array Nat) := do
  if l == 0 then return acc
  let (a, tl) ← head! l
  toArr tl (acc.push a)

/-- Compile a Yolo script into raw-term text. `lhs`/`rhs` are atom indices, `nAtoms` their number. -/
def compileScript (lvl : String) (nAtoms : Nat) (lhs rhs : Array Nat) (steps : Array Step) :
    Except String Compiled := do
  let u := "{" ++ lvl ++ "}"
  let pre := s!"P bi aff"
  let go : EmM (Except String Compiled) := do
    let hlt0 ← ofArray lhs
    let hrt0 ← ofArray rhs
    let mut hla := 0; let mut hlt := hlt0; let mut hra := 0; let mut hrt := hrt0
    let mut prf : Array String := #[]     -- step k: text up to (excluding) the proof of the rest
    for st in steps do
      match st with
      | .acc =>
        if hlt == 0 then return .error "acc_other_left on empty hlt"
        let (x, ll) ← head! hlt
        prf := prf.push s!"(@acc_other_left.{u} {pre} a{x} $E {← side hra hrt} $L{ll} $L{hla}"
        hla ← cons x hla; hlt := ll
      | .empL =>
        if hlt == 0 then return .error "emp_left on empty hlt"
        let (_, l') ← head! hlt
        prf := prf.push s!"(@emp_left.{u} {pre} ($ys $L{hla}) $E {← side hra hrt} $L{l'}"
        hlt := l'
      | .cancel j =>
        if hlt != 0 || hrt == 0 then return .error "process_cancel_right_ in a bad state"
        let (h, ll) ← head! hrt
        prf := prf.push s!"(@process_cancel_right_.{u} {pre} a{h} ($ys $L{hra}) $E {j} $L{ll} $L{hla} ($refl a{h})"
        hla ← erase hla j; hrt := ll
      | .keep =>
        if hrt == 0 then return .error "keep_right on empty hrt"
        let (h, l') ← head! hrt
        prf := prf.push s!"(@keep_right.{u} {pre} a{h} {← side hla hlt} $E $L{l'} $L{hra}"
        hra ← cons h hra; hrt := l'
      | .empR =>
        if hrt == 0 then return .error "emp_right on empty hrt"
        let (_, l') ← head! hrt
        prf := prf.push s!"(@emp_right.{u} {pre} {← side hla hlt} ($ys $L{hra}) $E $L{l'}"
        hrt := l'
      | .final => pure ()
    if hlt != 0 || hrt != 0 then return .error "script ended with unprocessed conjuncts"
    let closed := hla == 0 && hra == 0
    let last :=
      if closed then s!"(@final_left_right.{u} {pre} ($sep $E ($sep $E $E)))"
      else s!"(@refl_left_right'.{u} {pre} ($ys $L{hla}) ($ys $L{hra}) res)"
    let resBinder ←
      if closed then pure ""
      else pure s!" (res : (@Iris.BI.BIBase.Entails.{u} P (@Iris.BI.toBIBase.{u} P bi) (@sep.{u} P bi {← listInline lvl hla}) (@sep.{u} P bi {← listInline lvl hra})))"
    let s ← get
    let mut out := "fun (P : Type." ++ u ++ ") (bi : (@Iris.BI." ++ u ++ " P)) (aff : (@Iris.BI.BIAffine." ++ u ++ " P bi))"
    if nAtoms > 0 then
      out := out ++ " ("
      for i in [0:nAtoms] do out := out ++ s!"a{i} "
      out := out ++ ": P)"
    out := out ++ resBinder ++ " =>\n"
    out := out ++ s!"raw_let $B := (@Iris.BI.toBIBase.{u} P bi);\n"
    out := out ++ s!"raw_let $sep := (@Iris.BI.BIBase.sep.{u} P $B);\n"
    out := out ++ s!"raw_let $ys := (@sep.{u} P bi);\n"
    out := out ++ s!"raw_let $cons := (@List.cons.{u} P);\n"
    out := out ++ s!"raw_let $L0 := (@List.nil.{u} P);\n"
    out := out ++ s!"raw_let $E := ($ys $L0);\n"
    out := out ++ "raw_let $refl := fun x : P => (@Eq.refl.{(succ " ++ lvl ++ ")} (@Option." ++ u ++ " P) (@Option.some." ++ u ++ " P x));\n"
    for d in s.defs do out := out ++ d ++ "\n"
    out := out ++ s!"raw_let $p{prf.size} := {last};\n"
    for k' in [0:prf.size] do
      let k := prf.size - 1 - k'
      out := out ++ s!"raw_let $p{k} := {prf[k]!} $p{k+1});\n"
    out := out ++ s!"(@init_proof_reconstruction.{u} {pre} ($ys $L{hlt0}) ($ys $L{hrt0}) $p0)"
    return .ok { text := out, hla := (← toArr hla), hra := (← toArr hra), hasRes := !closed }
  (go.run ({ } : Em)).1

register_option yolo.raw.check : Bool := { defValue := false, descr := "Meta-check the raw term (debug)" }

open Lean.Elab.RawTerm in
elab "yolo_raw" : tactic => withMainContext do
  let decl := (← Term.getDeclName?).getD .anonymous
  let goal ← getMainGoal
  -- 1. Yolo's search, unchanged.  It records its script in `tacticScriptRef`.
  let saved ← saveState
  let (_, tSearch) ← timeIt (evalTactic (← `(tactic| hMain)))
  saved.restore
  emit decl "raw.search_us" (us tSearch)
  let some scripts := (← tacticScriptRef.get).get? decl | throwError "yolo_raw: no script recorded"
  let script := scripts.back!
  emit decl "raw.script_steps" (toString script.size)
  -- 2. certificate → raw text
  let t0 ← IO.monoNanosNow
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some (prop, bib, q, r) := target.app4? ``Iris.BI.BIBase.Entails | throwError "yolo_raw: not an entailment"
  let lvl := target.getAppFn.constLevels![0]!
  let bi := bib.appArg!
  unless isRightNested q && isRightNested r do
    throwError "yolo_raw: unsupported: `∗` is not right-nested (needs an associativity proof)"
  let mut atoms : Array Expr := #[]
  let mut idx : Std.HashMap Expr Nat := ∅
  let mut lhs := #[]; let mut rhs := #[]
  for (e, isL) in (flattenSep q #[]).map (·, true) ++ (flattenSep r #[]).map (·, false) do
    let i ← match idx[e]? with
      | some i => pure i
      | none => do
        let i := atoms.size
        atoms := atoms.push e; idx := idx.insert e i
        pure i
    if isL then lhs := lhs.push i else rhs := rhs.push i
  let mut steps := #[]
  for stx in script do
    match parseStep stx with
    | .ok s => steps := steps.push s
    | .error msg => throwError "yolo_raw: {msg}"
  let c ← match compileScript (levelToRaw lvl) atoms.size lhs rhs steps with
    | .ok c => pure c
    | .error msg => throwError "yolo_raw: {msg}"
  let t1 ← IO.monoNanosNow
  emit decl "raw.emit_us" (us (t1 - t0))
  emit decl "raw.text_bytes" (toString c.text.utf8ByteSize)
  emit decl "raw.text_raw_lets" (toString ((c.text.splitOn "raw_let ").length - 1))
  if let some path ← IO.getEnv "YOLO_RAW_DUMP" then
    IO.FS.writeFile s!"{path}/{decl}.raw" c.text
  -- 3. raw text → Expr (no elaboration)
  let (res, tParse) ← timeIt (parse c.text (allowHoles := false) (check := yolo.raw.check.get (← getOptions)))
  emit decl "raw.parse_us" (us tParse)
  -- 4. instantiate the closed term with the goal's PROP, instances and atoms
  let t2 ← IO.monoNanosNow
  let aff ← synthInstance (mkApp2 (mkConst ``Iris.BI.BIAffine [lvl]) prop bi)
  let mut args := #[prop, bi, aff] ++ atoms
  let mut newGoals := []
  if c.hasRes then
    let mkStar (xs : Array Nat) : Expr :=
      if xs.isEmpty then mkApp2 (mkConst ``Iris.BI.BIBase.emp [lvl]) prop bib
      else (xs.pop.foldr (fun a acc => mkApp4 (mkConst ``Iris.BI.BIBase.sep [lvl]) prop bib atoms[a]! acc) atoms[xs.back!]!)
    let resTy := mkApp4 (mkConst ``Iris.BI.BIBase.Entails [lvl]) prop bib (mkStar c.hla) (mkStar c.hra)
    let m ← mkFreshExprSyntheticOpaqueMVar resTy
    args := args.push m
    newGoals := [m.mvarId!]
  let pf := res.expr.beta args
  let t3 ← IO.monoNanosNow
  emit decl "raw.instantiate_us" (us (t3 - t2))
  goal.assign pf
  replaceMainGoal newGoals

end YoloBench
