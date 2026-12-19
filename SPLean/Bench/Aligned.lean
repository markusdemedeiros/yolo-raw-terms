import SPLean.Bench.RawEmit

/-!
`yolo_raw2`: the same Yolo search and the same certificate as `yolo_raw`, compiled to a proof term
whose shape is chosen for the kernel instead of for tactic replay.

Yolo's reconstruction lemmas state the cancellation with `l'[j]?` and `l'.eraseIdx j`, so the kernel
has to *evaluate* list functions to see that one step's premise is the next step's conclusion.
Here every premise is syntactically the conclusion of the proof plugged into it: the cancelled atom
is moved to the front of the right-nested `∗` chain by explicit `al_lift` steps, and all chains are
shared through `raw_let`.  The kernel only infers types and compares identical terms.

Scope: goals `a₁ ∗ … ∗ aₙ ⊢ b₁ ∗ … ∗ bₙ` that Yolo closes completely (scripts of the form
`acc_other_left`ⁿ, `process_cancel_right_`ⁿ).  Needs only `BI`, not `BIAffine`.
-/

open Lean Elab Tactic Meta
open Iris.BI hiding sep Embed

namespace YoloBench

section
variable {PROP : Type u} [Iris.BI PROP]

theorem al_refl {h : PROP} : h ⊢ h := BIBase.Entails.rfl
theorem al_swap {x h : PROP} : x ∗ h ⊢ h ∗ x := sep_comm.1
theorem al_lift {a T h T' : PROP} (H : T ⊢ h ∗ T') : a ∗ T ⊢ h ∗ (a ∗ T') :=
  (sep_mono_right H).trans sep_left_comm.1
theorem al_cancel {T h T' R : PROP} (e : T ⊢ h ∗ T') (r : T' ⊢ R) : T ⊢ h ∗ R :=
  e.trans (sep_mono_right r)
end

/-- Emitter: hash-consed right-nested chains `x ∗ tail`, id 0 = "no tail" (single atom). -/
structure Em2 where
  defs : Array String := #[]
  nodes : Array (Nat × Nat) := #[(0, 0)]     -- id ↦ (atom, tail id); id 0 unused
  idx : Std.HashMap (Nat × Nat) Nat := ∅
  nPf : Nat := 0

abbrev Em2M := StateM Em2

/-- chain with head atom `a` and tail chain `tl` (`tl = 0`: the chain is just `a`) -/
def chain (a tl : Nat) : Em2M Nat := do
  let s ← get
  if let some i := s.idx[(a, tl)]? then return i
  let i := s.nodes.size
  let d := if tl == 0 then s!"raw_let $T{i} := a{a};" else s!"raw_let $T{i} := ($sep a{a} $T{tl});"
  set { s with nodes := s.nodes.push (a, tl), idx := s.idx.insert (a, tl) i, defs := s.defs.push d }
  return i

def chainOf (xs : Array Nat) : Em2M Nat := do
  let mut t := 0
  for k in [0:xs.size] do t ← chain xs[xs.size - 1 - k]! t
  return t

def pf (body : String) : Em2M String := do
  let s ← get
  set { s with nPf := s.nPf + 1, defs := s.defs.push s!"raw_let $x{s.nPf} := {body};" }
  return s!"$x{s.nPf}"

/-- `T ⊢ h ∗ T'` for `T = xs` (length ≥ 2), `h = xs[p]`; returns (proof name, id of `T'`). -/
def extract (u : String) (xs : Array Nat) (p : Nat) : Em2M (String × Nat) := do
  let m := xs.size
  -- suffix chains: suf[i] = chain of xs[i..]
  let mut suf := Array.replicate (m + 1) 0
  for k in [0:m] do
    let i := m - 1 - k
    suf := suf.set! i (← chain xs[i]! suf[i+1]!)
  let h := xs[p]!
  -- innermost proof and the remainder chain at that level
  let mut (prf, rest, lvl) ← (do
    if p + 1 < m then
      -- suffix at p is `h ∗ suf[p+1]`
      pure ((← pf s!"(@YoloBench.al_refl.{u} P bi $T{suf[p]!})"), suf[p+1]!, p)
    else
      -- h is last: suffix at p-1 is `x ∗ h`
      let x := xs[p-1]!
      let r ← chain x 0
      pure ((← pf s!"(@YoloBench.al_swap.{u} P bi a{x} a{h})"), r, p - 1) : Em2M (String × Nat × Nat))
  -- lift over the prefix xs[0..lvl)
  for k in [0:lvl] do
    let i := lvl - 1 - k
    let rest' ← chain xs[i]! rest
    prf ← pf s!"(@YoloBench.al_lift.{u} P bi a{xs[i]!} $T{suf[i+1]!} a{h} $T{rest} {prf})"
    rest := rest'
  return (prf, rest)

def compileAligned (lvl : String) (nAtoms : Nat) (lhs rhs : Array Nat) (steps : Array Step) :
    Except String String := do
  let u := "{" ++ lvl ++ "}"
  let n := lhs.size
  let steps := steps.filter (fun s => match s with | .final => false | _ => true)
  unless rhs.size == n && n ≥ 1 && steps.size == 2 * n do
    throw "yolo_raw2: unsupported script shape"
  let mut js := #[]
  for k in [0:2*n] do
    match steps[k]!, decide (k < n) with
    | .acc, true => pure ()
    | .cancel j, false => js := js.push j
    | _, _ => throw "yolo_raw2: unsupported script shape"
  let go : Em2M (Except String String) := do
    -- right-hand side chains R_k
    let mut rs := Array.replicate (n + 1) 0
    for k' in [0:n] do
      let k := n - 1 - k'
      rs := rs.set! k (← chain rhs[k]! rs[k+1]!)
    let t0 ← chainOf lhs
    -- forward pass: extraction proofs and the shrinking left chain
    let mut cur := lhs
    let mut exts : Array (String × Nat × Nat × Nat) := #[]   -- (proof, T, h, T')
    for k in [0:n-1] do
      let j := js[k]!
      if j ≥ cur.size then return .error "yolo_raw2: bad index"
      let p := cur.size - 1 - j       -- Yolo's `hla` is the left side reversed
      if cur[p]! != rhs[k]! then
        -- the atoms are only definitionally equal; keep the left one in the chain
        pure ()
      let tId ← chainOf cur
      let (e, t') ← extract u cur p
      exts := exts.push (e, tId, cur[p]!, t')
      cur := cur.eraseIdx! p
    -- last atom
    let mut prf ← pf s!"(@YoloBench.al_refl.{u} P bi a{cur[0]!})"
    -- backward pass
    for k' in [0:n-1] do
      let k := n - 2 - k'
      let (e, tId, h, t') := exts[k]!
      prf ← pf s!"(@YoloBench.al_cancel.{u} P bi $T{tId} a{h} $T{t'} $T{rs[k+1]!} {e} {prf})"
    let s ← get
    let mut out := "fun (P : Type." ++ u ++ ") (bi : (@Iris.BI." ++ u ++ " P)) ("
    for i in [0:nAtoms] do out := out ++ s!"a{i} "
    out := out ++ ": P) =>\n"
    out := out ++ s!"raw_let $sep := (@Iris.BI.BIBase.sep.{u} P (@Iris.BI.toBIBase.{u} P bi));\n"
    for d in s.defs do out := out ++ d ++ "\n"
    out := out ++ prf
    let _ := t0
    return .ok out
  (go.run ({ } : Em2)).1

open Lean.Elab.RawTerm in
elab "yolo_raw2" : tactic => withMainContext do
  let decl := (← Term.getDeclName?).getD .anonymous
  let goal ← getMainGoal
  let saved ← saveState
  let (_, tSearch) ← timeIt (evalTactic (← `(tactic| hMain)))
  saved.restore
  emit decl "raw.search_us" (us tSearch)
  let some scripts := (← tacticScriptRef.get).get? decl | throwError "yolo_raw2: no script recorded"
  let script := scripts.back!
  let t0 ← IO.monoNanosNow
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  let some (prop, bib, q, r) := target.app4? ``Iris.BI.BIBase.Entails | throwError "yolo_raw2: not an entailment"
  let lvl := target.getAppFn.constLevels![0]!
  let bi := bib.appArg!
  unless isRightNested q && isRightNested r do
    throwError "yolo_raw2: unsupported: `∗` is not right-nested"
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
    | .error msg => throwError "yolo_raw2: {msg}"
  let text ← match compileAligned (levelToRaw lvl) atoms.size lhs rhs steps with
    | .ok c => pure c
    | .error msg => throwError "{msg}"
  let t1 ← IO.monoNanosNow
  emit decl "raw.emit_us" (us (t1 - t0))
  emit decl "raw.text_bytes" (toString text.utf8ByteSize)
  emit decl "raw.text_raw_lets" (toString ((text.splitOn "raw_let ").length - 1))
  if let some path ← IO.getEnv "YOLO_RAW_DUMP" then
    IO.FS.writeFile s!"{path}/{decl}.raw2" text
  let (res, tParse) ← timeIt (parse text (allowHoles := false) (check := yolo.raw.check.get (← getOptions)))
  emit decl "raw.parse_us" (us tParse)
  let t2 ← IO.monoNanosNow
  let pf := res.expr.beta (#[prop, bi] ++ atoms)
  let t3 ← IO.monoNanosNow
  emit decl "raw.instantiate_us" (us (t3 - t2))
  goal.assign pf
  replaceMainGoal []

end YoloBench
