import SPLean.Extra.NWO_general
import Lean

/-!
Benchmark harness for the "Yolo emits raw terms" experiment (not part of Yolo).

* `timed "label" => tacs`      : wall-clock time of a tactic block.
* `#copy_scripts A B`          : hand Yolo's recorded scripts from namespace component `A` to `B`.
* `yolo_raw`                   : Yolo search (`hMain`), then compile the recorded script into raw-term
                                 text (no elaborator), `RawTerm.parse` it, and close the goal with it.
* `#raw_bench c [reps]`        : for constant `c`: term statistics, raw text size, `exprToRaw` time,
                                 `RawTerm.parse` time, kernel time in several declaration forms.

Every metric is printed on stdout as `BENCH<TAB>decl<TAB>key<TAB>value`.
-/

open Lean Elab Tactic Meta Command

namespace YoloBench

def emit (decl : Name) (key : String) (val : String) : IO Unit :=
  IO.println s!"BENCH\t{decl}\t{key}\t{val}"

def us (ns : Nat) : String := toString (ns / 1000)

/-- Run `x`, returning its result and elapsed nanoseconds. -/
def timeIt [Monad m] [MonadLiftT BaseIO m] (x : m α) : m (α × Nat) := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  let a ← x
  let t1 ← (IO.monoNanosNow : BaseIO Nat)
  return (a, t1 - t0)

elab "timed " label:str " => " tac:tacticSeq : tactic => do
  let decl := (← Term.getDeclName?).getD .anonymous
  let (_, ns) ← timeIt (evalTactic tac)
  emit decl label.getString (us ns)

elab "#copy_scripts " src:ident dst:ident : command => do
  -- Yolo keeps recorded scripts in `tacticScriptRef`, keyed by declaration name.  For every key
  -- with a `src` component, store the same script under the name with `dst` in its place, and
  -- reset that name's replay position.
  let rename (n : Name) : Name :=
    (n.components.map (fun c => if c == src.getId then dst.getId else c)).foldl Name.append .anonymous
  let entries := (← tacticScriptRef.get).toList.filterMap fun (n, s) =>
    if rename n == n then none else some (rename n, s)
  for (n, s) in entries do
    tacticScriptRef.modify (·.insert n s)
    currentPositionInTacticScriptRef.modify (·.insert n 0)

/-! ## Term statistics -/

partial def treeSize (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => do pure (1 + (← treeSize f) + (← treeSize a))
    | .lam _ t b _ | .forallE _ t b _ => do pure (1 + (← treeSize t) + (← treeSize b))
    | .letE _ t v b _ => do pure (1 + (← treeSize t) + (← treeSize v) + (← treeSize b))
    | .mdata _ b | .proj _ _ b => do pure (1 + (← treeSize b))
    | _ => pure 1
  modify (·.insert e n)
  return n

partial def depth (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if let some n := (← get)[e]? then return n
  let n ← match e with
    | .app f a => do pure (1 + max (← depth f) (← depth a))
    | .lam _ t b _ | .forallE _ t b _ => do pure (1 + max (← depth t) (← depth b))
    | .letE _ t v b _ => do pure (1 + max (← depth t) (max (← depth v) (← depth b)))
    | .mdata _ b | .proj _ _ b => do pure (1 + (← depth b))
    | _ => pure 1
  modify (·.insert e n)
  return n

/-- (tree size, number of distinct subterms up to structural equality, depth) -/
def termStats (e : Expr) : Nat × Nat × Nat :=
  let (ts, memo) := (treeSize e).run ∅
  let (d, _) := (depth e).run ∅
  (ts, memo.size, d)

/-! ## Kernel timing -/

def kernelAdd (kenv : Kernel.Environment) (decl : Declaration) :
    IO (Nat × Option Kernel.Environment × String) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => kenv.addDeclCore 0 0 decl none
  let t1 ← IO.monoNanosNow
  match r with
  | .ok k => return (t1 - t0, some k, "")
  | .error e =>
    let msg ← (e.toMessageData Options.empty).toString
    return (t1 - t0, none, msg.take 300 |>.toString)

def median (xs : Array Nat) : Nat :=
  let ys := xs.qsort (· < ·)
  if ys.isEmpty then 0 else ys[ys.size / 2]!

def fmtSamples (xs : Array Nat) : String :=
  let ys := xs.qsort (· < ·)
  s!"{us (median xs)}\tmin={us ys[0]!}\tmax={us ys[ys.size-1]!}\tn={ys.size}"

/-- Time kernel checking of `(ty, val)` in several declaration forms. -/
def kernelForms (decl : Name) (tag : String) (kenv : Kernel.Environment) (lps : List Name)
    (ty val : Expr) (reps : Nat) : IO Unit := do
  let mut thm := #[]; let mut defn := #[]; let mut opq := #[]; let mut sdef := #[]; let mut sthm := #[]
  for i in [0:reps] do
    let nm := decl ++ (`_kbench).appendIndexAfter i
    -- theorem, statement inline
    let (t, k, msg) ← kernelAdd kenv (.thmDecl { name := nm, levelParams := lps, type := ty, value := val })
    if k.isNone then emit decl s!"{tag}.kernel_thm_ERROR" msg; return
    thm := thm.push t
    -- definition (opaque hints), statement inline
    let (t, k, msg) ← kernelAdd kenv (.defnDecl { name := nm, levelParams := lps, type := ty, value := val, hints := .opaque, safety := .safe })
    if k.isNone then emit decl s!"{tag}.kernel_defn_ERROR" msg; return
    defn := defn.push t
    let (t, k, msg) ← kernelAdd kenv (.opaqueDecl { name := nm, levelParams := lps, type := ty, value := val, isUnsafe := false })
    if k.isNone then emit decl s!"{tag}.kernel_opaque_ERROR" msg; return
    opq := opq.push t
    -- statement behind a definition: `def S : Prop := ty`, then `theorem t : S := val`
    let sn := nm ++ `S
    let (t, k, msg) ← kernelAdd kenv (.defnDecl { name := sn, levelParams := lps, type := .sort .zero, value := ty, hints := .abbrev, safety := .safe })
    let some k1 := k | emit decl s!"{tag}.kernel_stmtdef_ERROR" msg; return
    sdef := sdef.push t
    let (t, k, msg) ← kernelAdd k1 (.thmDecl { name := nm, levelParams := lps, type := .const sn (lps.map mkLevelParam), value := val })
    if k.isNone then emit decl s!"{tag}.kernel_thm_behind_def_ERROR" msg; return
    sthm := sthm.push t
  emit decl s!"{tag}.kernel_thm_us" (fmtSamples thm)
  emit decl s!"{tag}.kernel_defn_us" (fmtSamples defn)
  emit decl s!"{tag}.kernel_opaque_us" (fmtSamples opq)
  emit decl s!"{tag}.kernel_stmt_def_us" (fmtSamples sdef)
  emit decl s!"{tag}.kernel_thm_behind_def_us" (fmtSamples sthm)

/-- Structural equality modulo `mdata`. -/
def eqModMData (a b : Expr) : Bool :=
  let strip (e : Expr) := e.replace fun | .mdata _ b => some b | _ => none
  strip a == strip b

open Lean.Elab.RawTerm in
elab "#raw_bench " id:ident reps:(num)? : command => do
  let reps := (reps.map (·.getNat)).getD 5
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some ci := env.find? n | throwError "not found"
  let some val := ci.value? (allowOpaque := true) | throwError "no value"
  let ty := ci.type
  let lps := ci.levelParams
  let kenv := env.toKernelEnv
  let (ts, dag, d) := termStats val
  let (tts, tdag, td) := termStats ty
  emit n "term.has_sorry" (toString (val.find? (·.isConstOf ``sorryAx)).isSome)
  emit n "term.tree_size" (toString ts)
  emit n "term.dag_size" (toString dag)
  emit n "term.depth" (toString d)
  emit n "type.tree_size" (toString tts)
  emit n "type.dag_size" (toString tdag)
  emit n "type.depth" (toString td)
  -- kernel, original Expr
  kernelForms n "orig" kenv lps ty val reps
  -- the normal `addDecl` route (share-common + kernel + bookkeeping)
  let mut adds := #[]
  for i in [0:reps] do
    let nm := n ++ (`_abench).appendIndexAfter i
    let s ← get
    let (_, t) ← timeIt <| liftCoreM <| addDecl (.thmDecl { name := nm, levelParams := lps, type := ty, value := val })
    set s
    adds := adds.push t
  emit n "orig.addDecl_thm_us" (fmtSamples adds)
  -- raw text
  liftTermElabM do
    -- printing
    let mut pr := #[]; let mut text := ""
    for _ in [0:reps] do
      let (s, t) ← timeIt (Delab.exprToRaw val)
      text := s; pr := pr.push t
    emit n "raw.share.print_us" (fmtSamples pr)
    emit n "raw.share.bytes" (toString text.utf8ByteSize)
    emit n "raw.share.raw_lets" (toString ((text.splitOn "raw_let ").length - 1))
    let (tyText, tyT) ← timeIt (Delab.exprToRaw ty)
    emit n "raw.type.print_us" (us tyT)
    emit n "raw.type.bytes" (toString tyText.utf8ByteSize)
    -- without sharing (bounded)
    let limit := 200 * 1000 * 1000
    try
      let (s, t) ← timeIt (Delab.exprToRaw val (share := false) (maxBytes := limit))
      emit n "raw.noshare.bytes" (toString s.utf8ByteSize)
      emit n "raw.noshare.print_us" (us t)
      if s.utf8ByteSize < limit then
        let mut ps := #[]; let mut e := val
        for _ in [0:(min reps 3)] do
          let (r, t) ← timeIt (parse s (allowHoles := false))
          e := r.expr; ps := ps.push t
        emit n "raw.noshare.parse_us" (fmtSamples ps)
        let (pts, pdag, _) := termStats e
        emit n "raw.noshare.parsed_tree_size" (toString pts)
        emit n "raw.noshare.parsed_dag_size" (toString pdag)
        kernelForms n "raw.noshare" kenv lps ty e (min reps 3)
    catch ex =>
      emit n "raw.noshare.ERROR" ((← ex.toMessageData.toString).take 200 |>.toString)
    -- parsing, with sharing
    let mut ps := #[]; let mut e := val
    for _ in [0:reps] do
      let (r, t) ← timeIt (parse text (allowHoles := false))
      e := r.expr; ps := ps.push t
    emit n "raw.share.parse_us" (fmtSamples ps)
    emit n "raw.share.roundtrip_equal" (toString (eqModMData e val))
    let (r, _) ← timeIt (parse tyText (allowHoles := false))
    let tyP := r.expr
    let (pts, pdag, _) := termStats e
    emit n "raw.share.parsed_tree_size" (toString pts)
    emit n "raw.share.parsed_dag_size" (toString pdag)
    -- kernel on the parsed value against the original statement, and against the parsed statement
    kernelForms n "raw.share" kenv lps ty e reps
    kernelForms n "raw.share_rawtype" kenv lps tyP e reps

end YoloBench
