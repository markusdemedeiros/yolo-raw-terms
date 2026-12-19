/-
Derived from the Yolo paper artifact (Zenodo record 20366499, YOLO_artefact.zip,
YOLO/case-studies/iris-lean/SPLean/Extra/NWO_general.lean), by Valentin Mikhalchuk, Vladimir Gladshtein and
Ilya Sergey, licensed under the Apache License 2.0 (see LICENSES/Apache-2.0.txt).
MODIFIED for this package: ported to Lean v4.38.0-rc1 and Iris-Lean v4.38-rc1, and the Mathlib
import removed. NOTICE.md lists every change; `git log -p -- SPLean/Extra/NWO_general.lean` shows them.
-/
import Iris.BI
import Iris.ProofMode
import Qq
import Iris.Algebra.OFE


import Lean
import Lean.Elab.Tactic
import Batteries.Lean.Meta.UnusedNames
import Qq
import Ssreflect.Lang
import SPLean.Common.Util

open Iris.BI hiding sep Embed













open Lean Lean.Expr Lean.Meta Qq
open Lean Elab Command Term Meta Tactic
open Lean.Quote


open Iris.Std
open Iris.BI.BIBase hiding sep


macro:25 P:term:29 " ==> " Q:term:25 : term => ``(BIBase.Entails iprop($P) iprop($Q))

def customHave (t : Expr) : TacticM Unit :=
  withMainContext do
    let mvarId ← getMainGoal
    let val ← mkSorry t (synthetic := true)
    mvarId.withContext do
      let mvarIdNew ← mvarId.assert `h t val
      replaceMainGoal [val.mvarId!, mvarIdNew]




declare_syntax_cat hint

syntax term : hint
syntax "?" : hint

declare_syntax_cat hints
syntax "[" (ppSpace colGt hint),* "]" : hints










structure TStar
structure TPure where
  e : Expr
structure TAtomic where
  e : Expr
structure TEmp
structure TWand
structure TExists where
  n : Name
  t : Expr
structure TForall where
  n : Name
  t : Expr



instance : Inhabited TStar := ⟨TStar.mk⟩
instance : Inhabited TPure := ⟨TPure.mk Inhabited.default⟩
instance : Inhabited TAtomic := ⟨TAtomic.mk Inhabited.default⟩
instance : Inhabited TEmp := ⟨TEmp.mk⟩
instance : Inhabited TWand := ⟨TWand.mk⟩
instance : Inhabited TExists := ⟨TExists.mk Inhabited.default Inhabited.default ⟩
instance : Inhabited TForall := ⟨TForall.mk Inhabited.default Inhabited.default ⟩

instance {α β : Type} [Inhabited α] : Inhabited (α ⊕ β) := ⟨Sum.inl default⟩


class Inject (α : Type) (β : Type) where
  inject : α → β


instance {α : Type} : Inject α α where
  inject := id


instance {α β : Type} : Inject α (Sum α β) where
  inject := Sum.inl


instance {α β γ : Type} [Inject α β] : Inject α (Sum γ β) where
  inject x := Sum.inr (Inject.inject x)


inductive hprop (α : Type) where
  | hop (op : α) (args : List (hprop α)) : hprop α
deriving Inhabited, BEq, Repr





instance [Inhabited α] : Inhabited (hprop α) :=
  { default := hprop.hop (Inhabited.default) [] }

structure hState (α : Type) where
  hla   : List (hprop α)
  hlw   : List (hprop α)
  hlt   : List (hprop α)
  ----
  hra   : List (hprop α)
  hrt   : List (hprop α)

  tacticScript : Array Syntax




class ToExprT (α : Type) where
  toExpr (op : α) (args : List Expr) : MetaM Expr

partial def ToExprTSum {α β : Type} [ToExprT α] [ToExprT β] (x : Sum α β) (y : List Expr) : MetaM Expr:=
  match x with
  | Sum.inl a => ToExprT.toExpr a y
  | Sum.inr b => ToExprT.toExpr b y

instance {α β : Type} [ToExprT α] [ToExprT β] : ToExprT (Sum α β) where
  toExpr x y := ToExprTSum x y


instance : ToExprT TEmp where
  toExpr _x _y := do
    let prop ← propTypeRef.get
    mkAppOptM ``Iris.BI.BIBase.emp #[prop, none]




instance : ToExprT TPure where
  toExpr x _y := return x.e

instance : ToExprT TAtomic where
  toExpr x _y := return x.e

instance : ToExprT TWand where
  toExpr _x y := do
    let (h₁, h₂) := (y[0]!, y[1]!)
    mkAppM ``Iris.BI.BIBase.wand #[h₁, h₂]

instance : ToExprT TStar where
  toExpr _x y := do
    match y with
    | [] =>
      let prop ← propTypeRef.get
      mkAppOptM ``Iris.BI.BIBase.emp #[prop, none]
    | [h] => return h
    | h :: hs =>
      let base := h
      hs.foldlM (init := base) fun acc h' => do
        mkAppM ``Iris.BI.BIBase.sep #[acc, h']

instance : ToExprT TExists where
  toExpr x y := do
    let body := y[0]!
    mkAppM ``Iris.BI.BIBase.exists #[Lean.mkLambda x.n BinderInfo.default x.t body]

instance : ToExprT TForall where
  toExpr x y := do
    let body := y[0]!
    mkAppM ``Iris.BI.BIBase.forall #[Lean.mkLambda x.n BinderInfo.default x.t body]









class Embed (sub sup : Type) where
  inj :  sub → sup
  prj :  sup → Option sub

-- Base case: f :<: f
instance  : Embed f f where
  inj := id
  prj := some

-- Left injection: f :<: (f :+: g)
instance  : Embed f (Sum f g) where
  inj := Sum.inl
  prj s := match s with
    | Sum.inl fx => some fx
    | Sum.inr _ => none

-- Right injection (recursive): f :<: (h :+: g) if f :<: g
instance [Embed f g] : Embed f (Sum h g) where
  inj x := Sum.inr (Embed.inj x)
  prj s := match s with
    | Sum.inl _ => none
    | Sum.inr gx => Embed.prj gx


def matchExpr {f g : Type}  [Embed g f] (expr : f) : Option g :=
  match expr with
  | t => Embed.prj t


def hprop.toList [Embed (TStar) α] (h : (hprop α)) : List (hprop α) :=
  match h with
  | .hop op ll =>
    match matchExpr op with
    | some TStar.mk => ll
    | _             => [h]

partial def Lean.Expr.toHprop [Inhabited α] [Embed (TStar) α] [Embed (TWand) α] [Embed TEmp α]  [Embed TAtomic α] [Embed TExists α] [Embed TForall α] (e : Expr) : (hprop α) :=
  match_expr e with
  | Iris.BI.BIBase.sep _ _ h₁ h₂ => hprop.hop (Embed.inj TStar.mk) <| go h₁ ++ go h₂
  | Iris.BI.BIBase.wand _ _ h₁ h₂ =>
  hprop.hop (Embed.inj TWand.mk) [Lean.Expr.toHprop h₁, Lean.Expr.toHprop h₂]
  | Iris.BI.emp _ _ => hprop.hop (Embed.inj TEmp.mk) []
  | Iris.BI.BIBase.exists _ _ _  j =>
    match j.consumeMData with
    | lam n tp bd _ => hprop.hop (Embed.inj (TExists.mk n tp)) [Lean.Expr.toHprop bd]
    | _ => panic! s!"{j} is not a valid existential quantifier"
  | Iris.BI.BIBase.forall _ _ _  j =>
    match j.consumeMData with
    | lam n tp bd _ =>
      hprop.hop (Embed.inj (TForall.mk n tp)) [Lean.Expr.toHprop bd]
    | _ => panic! s!"{j} is not a valid universal quantifier"
  | _ => hprop.hop (Embed.inj (TAtomic.mk e)) []
  where
go (e : Expr) : List (hprop α) :=
  match_expr e with
  | Iris.BI.BIBase.sep _ _ h₁ h₂ => go h₁ ++ go h₂
  | _ => [Lean.Expr.toHprop e]



partial def ListToExpr [ToExprT α] : List (hprop α) → MetaM (List Expr)
| [] => return []
| h::hs => match h with
  | .hop op args => do
    let args' ← ListToExpr args
    return (←(ToExprT.toExpr op args')) :: (←ListToExpr hs)


partial def hprop.toExpr [ToExprT α]: (hprop α) → MetaM Expr
  | hprop.hop op args => do
    ToExprT.toExpr op (←ListToExpr args)






def getEntailment [Inhabited α] [Embed (TStar) α] [Embed (TWand) α] [Embed TEmp α] [Embed TPure α] [Embed TAtomic α] [Embed TExists α] [Embed TForall α] : TacticM (hState α) :=
  withMainContext do
        let target :=  (← getMainTarget).consumeMData
        let some (propType,_, Q, R) := target.app4? ``Iris.BI.BIBase.Entails | throwError m!"{ target } not a xsimp goal"
        propTypeRef.set (some propType)
        return {  hla :=  [], hlw :=  [], hlt := (Lean.Expr.toHprop Q).toList,
                  hra :=  [], hrt := (Lean.Expr.toHprop R).toList
                  tacticScript := #[] }


/-
def printhprop (h : hprop) : MessageData :=
  match h with
  | .sep l => go l "" true
  | .pure e => m!"(pure : {e})"
  | .atomic e => (m!" {e} ")
  | .top => m!"htop"
  | .emp => m!"emp"
  | .wand h₁ h₂ => m!"({printhprop h₁} -∗ { printhprop h₂})"
  | .exists n e h => m!"exists {n} {e} {printhprop h}"
  | .forall n e h => m!"forall {n} {e} {printhprop h}"
  where
go (l : List hprop) (output : MessageData) (flag : Bool) : MessageData :=
  match l with
  | [] => output
  | x :: xs =>
    if flag then go xs (m!"{printhprop x}") false
    else go xs (m!"{output} ∗ {printhprop x}") false

-/


def Meta.isDefEqAssign (e e' : Expr) := withMainContext do
  let mvarId ← getMainGoal
  mvarId.withContext do
    withAssignableSyntheticOpaque <| Meta.isDefEq e e'


/-
def hprop.isDefEq (h : hprop) (h' : hprop)  : TacticM Bool := do
  match h, h' with
  | .sep l, .sep l'                   => go l l'
  | .pure e, .pure e'                 => Meta.isDefEqAssign e e'
  | .atomic e, .atomic e'             => Meta.isDefEqAssign e e'
  | .top, .top                        => return true
  | .emp, .emp                        => return true
  | .wand h₁ h₂, .wand h₁' h₂'        => h₁.isDefEq h₁' <&&> h₂.isDefEq h₂'
  | .exists n e h, .exists n' e' h'   => Meta.isDefEqAssign e e' <&&>  h.isDefEq h'
  | .forall n e h, .forall n' e' h'   => Meta.isDefEqAssign e e' <&&>  h.isDefEq h'
  | _, _                              => return false
  where
go (l : List hprop)  (l' : List hprop) :  TacticM Bool := do
  match l, l' with
  | h :: hs, h' :: hs' => h.isDefEq h' <&&> go hs hs'
  | [], []             => return true
  | _, _               => return false
-/


class TIsDefEq (α : Type) (β : Type) where
  isDefEq (op : α) (op' : β) (isArgsEq : Bool) : TacticM Bool



partial def TIsDefEqSum {α β γ : Type} [TIsDefEq α γ] [TIsDefEq β γ] (x : Sum α β) (y : γ) (isArgsEq : Bool): TacticM Bool:=
  match x with
  | Sum.inl a => TIsDefEq.isDefEq a y isArgsEq
  | Sum.inr b => TIsDefEq.isDefEq b y isArgsEq

instance {α β γ: Type}  [TIsDefEq α γ] [TIsDefEq β γ] : TIsDefEq (Sum α β) γ where
  isDefEq x y isArgsEq := TIsDefEqSum x y isArgsEq





instance [Embed TEmp γ]: TIsDefEq TEmp γ where
  isDefEq _x _y _isArgsEq :=
    match matchExpr _y with
    | some TEmp.mk => return true
    | _            => return false

instance [Embed TPure γ]: TIsDefEq TPure γ where
  isDefEq x y _isArgsEq :=
  match matchExpr y with
    | some (TPure.mk e') => Meta.isDefEqAssign x.e e'
    | _                 => return false

instance [Embed TAtomic γ]: TIsDefEq TAtomic γ where
  isDefEq x y _isArgsEq :=
    match matchExpr y with
    | some (TAtomic.mk e') => Meta.isDefEqAssign x.e e'
    | _                   => return false

instance [Embed TWand γ]: TIsDefEq TWand γ where
  isDefEq _x y isArgsEq := do
    match matchExpr y with
    | some (TWand.mk) =>
      if ¬isArgsEq then return false
      return true
    | _               => return false

instance [Embed TStar γ]: TIsDefEq TStar γ where
  isDefEq _x y isArgsEq := do
    match matchExpr y with
    | some (TStar.mk) =>
      if ¬isArgsEq then return false
      return true
    | _               => return false
instance [Embed TExists γ]: TIsDefEq TExists γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TExists.mk _n t) =>
      if ¬isArgsEq then return false
      Meta.isDefEqAssign x.t t
    | _               => return false

instance [Embed TForall γ]: TIsDefEq TForall γ where
  isDefEq x y isArgsEq := do
    match matchExpr y with
    | some (TForall.mk _n t) =>
      if ¬isArgsEq then return false
      Meta.isDefEqAssign x.t t
    | _               => return false








partial def isArgsEq [TIsDefEq α α] (ll l' : List (hprop α)) : TacticM Bool := do
match ll, l' with
| [], [] => return true
| h::hs, h'::hs' => match h, h' with
  | .hop op args, .hop op' args'  => do
    let isArgsEq' ← isArgsEq args args'
    let eq₁ ← TIsDefEq.isDefEq op op' isArgsEq'
    let eq₂ ← isArgsEq hs hs'
    return eq₁ && eq₂
| _, _ => return false

def hprop.isDefEq [TIsDefEq α α] (h h' : (hprop α)) : TacticM Bool :=
  do
    match h, h' with
    | .hop op args, .hop op' args' =>
      if args.length != args'.length then return false
      else
      TIsDefEq.isDefEq op op' (←isArgsEq args args')


      -- Example usage of hprop.isDefEq

def test_isDefEq : TacticM Unit := do
  let eTrue := Lean.mkConst ``True
  let pureTrue := hprop.hop (Inject.inject (TPure.mk eTrue)) []
  let emp' := hprop.hop (Inject.inject TEmp.mk) []
  let star1 := hprop.hop (Inject.inject TStar.mk) [pureTrue, emp']
  let star2 : hprop (Sum TStar (Sum TPure TEmp)):= hprop.hop (Inject.inject TStar.mk) [pureTrue, emp']
  let eq ← star1.isDefEq star2
  logInfo m!"isDefEq result: {eq}"

elab "test_isDefEq" : tactic => test_isDefEq

set_option linter.unusedTactic false in
example : True := by
  test_isDefEq
  trivial

def findIdxInternal [TIsDefEq α α] (ll : List (hprop α)) (h' : (hprop α)) : StateRefT ℕ (OptionT TacticM) (List (hprop α)) := do
  let h :: hs := ll | failure
  if ← h.isDefEq h' then
    return hs
  else
    modify (· + 1)
    let hs' ← findIdxInternal hs h'
    return h :: hs'

def findIdx [TIsDefEq α α] (ll : List (hprop α)) (h' : (hprop α)) : TacticM (Option (List (hprop α) × ℕ)) :=
  (findIdxInternal ll h').run 0

def extractAtomic (op : α) [Embed (TAtomic) α]  : Option TAtomic :=
    match matchExpr op with
    | some atomic => some atomic
    | _           => none






def myAddGoal (expr : Expr) : TacticM Unit :=
withMainContext do
  let newGoal ← mkFreshExprMVar expr
  let goals ← getGoals
  match goals with
  | [] => throwError "no goals"
  | mainGoal :: goals => setGoals (mainGoal :: newGoal.mvarId! :: goals)


def myAddGoalLeft (expr : Expr) : TacticM Unit :=
withMainContext do
  let newGoal ← mkFreshExprMVar expr
  let goals ← getGoals
  setGoals (newGoal.mvarId! :: goals)

def mkAndExprs (es : List Expr) : MetaM Expr := do
  match es with
  | []      => return mkConst ``True
  | [e]     => return e
  | e :: es => do
    let rest ← mkAndExprs es
    return mkApp2 (mkConst ``And) e rest




structure InstantiateState where
  old_fvars     : Array Expr
  fvars     : Array Expr
  i         : Nat

class TInstantiate (α : Type) (β : Type) where
  change_state (op : α) (inst_args : List (hprop β)) : StateRefT InstantiateState MetaM Unit
  instantiate (op : α) (inst_args : List (hprop β)) (subst : Expr) : StateRefT InstantiateState MetaM (hprop β)

partial def TInstantiateSumInstantiate {α β γ: Type} [TInstantiate α γ] [TInstantiate β γ]  (x : Sum α β) (y : List (hprop γ)) (subst : Expr) : StateRefT InstantiateState MetaM (hprop γ) :=
  match x with
  | Sum.inl a => TInstantiate.instantiate a y subst
  | Sum.inr b => TInstantiate.instantiate b y subst


partial def TInstantiateSumChangeState  {α β γ: Type} [TInstantiate α γ] [TInstantiate β γ] (x : Sum α β) (y : List (hprop γ)) : StateRefT InstantiateState MetaM Unit :=
  match x with
  | Sum.inl a => TInstantiate.change_state a y
  | Sum.inr b => TInstantiate.change_state b y


instance {α β : Type} [TInstantiate α γ] [TInstantiate β γ] : TInstantiate (Sum α β) γ where
  instantiate x y subst := TInstantiateSumInstantiate x y subst
  change_state x y := TInstantiateSumChangeState x y


instance [Embed TEmp γ]: TInstantiate TEmp γ where
  change_state _ _ := pure ( )
  instantiate _ _ _ _ _:= return hprop.hop (Embed.inj TEmp.mk) []

instance [Embed TPure γ]: TInstantiate TPure γ where
  change_state _ _ := pure ( )
  instantiate x _ subst:=  do
  let instSt ← MonadState.get
  let fvars := instSt.fvars
  return hprop.hop (Embed.inj (TPure.mk (x.e.instantiate (fvars.push subst)))) []
instance [Embed TAtomic γ]: TInstantiate TAtomic γ where
  change_state _ _ := pure ( )
  instantiate x _ subst := do
  let instSt ← MonadState.get
  let fvars := instSt.fvars
  return hprop.hop (Embed.inj (TAtomic.mk (x.e.instantiate (fvars.push subst)))) []
instance [Embed TWand γ]: TInstantiate TWand γ where
  change_state _ _ := pure ( )
  instantiate _ y _subst := do
    return hprop.hop (Embed.inj TWand.mk) y
instance [Embed TStar γ]: TInstantiate TStar γ where
  change_state _ _ := pure ( )
  instantiate _ y _subst := do
    return hprop.hop (Embed.inj TStar.mk) y

instance [Embed TExists γ]: TInstantiate TExists γ where
  change_state _x _y := do
    let instSt ← MonadState.get
    let fvars := instSt.fvars
    let i := instSt.i
    let new_fvars := fvars.push (Expr.bvar i)
    let new_i := i + 1
    modify fun st => { st with old_fvars := fvars, fvars := new_fvars, i := new_i }

  instantiate x y subst := do
    let instSt ← MonadState.get
    let fvars := instSt.old_fvars
    let newE := x.t.instantiate (fvars.push subst)
    return hprop.hop (Embed.inj (TExists.mk x.n newE)) y

instance [Embed TForall γ]: TInstantiate TForall γ where
  change_state _x _y := do
    let instSt ← MonadState.get
    let fvars := instSt.fvars
    let i := instSt.i
    let new_fvars := fvars.push (Expr.bvar i)
    let new_i := i + 1
    modify fun st => { st with old_fvars := fvars, fvars := new_fvars, i := new_i }

  instantiate x y subst := do
    let instSt ← MonadState.get
    let fvars := instSt.old_fvars
    let newE := x.t.instantiate (fvars.push subst)
    return hprop.hop (Embed.inj (TForall.mk x.n newE)) y


partial def InstantiateList [TInstantiate γ γ] (subst : Expr): List (hprop γ) → StateRefT InstantiateState MetaM (List (hprop γ))
| [] => return []
| h::hs => match h with
  | .hop op args => do
    TInstantiate.change_state op args
    let args' ← InstantiateList subst args
    let result ← TInstantiate.instantiate op args' subst
    return result :: (←InstantiateList subst hs)


partial def instantiate' [TInstantiate γ γ] (h : hprop γ) (subst : Expr) : StateRefT InstantiateState MetaM (hprop γ) :=
  match h with
  | hprop.hop op args => do
    TInstantiate.change_state op args
    let args' ← InstantiateList subst args
    let result ← TInstantiate.instantiate op args' subst
    return result


def hprop.instantiate [TInstantiate γ γ] (h : hprop γ) (subst : Expr) : MetaM (hprop γ) := do
  let initialState : InstantiateState := { old_fvars := #[], fvars := #[], i := 0 }
  let (result, _) ← (instantiate' h subst).run initialState
  return result




class Eval (α : Type) (β : Type) [TIsDefEq β β] [TInstantiate β β] [Inhabited β] where
  evaluate (op : α) (h : hprop β) : StateRefT (hState β) TacticM Unit
  evaluateWand (op : α) (h₁ : hprop β) (h₂ : hprop β) : StateRefT (hState β) TacticM Unit
  evaluateR (op : α) (h : hprop β) : StateRefT (hState β) TacticM Unit
  evaluateLR (op : α) (h : hprop β) : StateRefT (hState β) TacticM Bool

partial def evalSum {α β γ: Type} [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ] [Eval β γ] (x : Sum α β) (y : hprop γ) : StateRefT (hState γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluate a y
  | Sum.inr b => Eval.evaluate b y


partial def evalSumWand {α β γ: Type} [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ ] [Eval α γ] [Eval β γ] (x : Sum α β) (y : hprop γ) (z : hprop γ) : StateRefT (hState γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluateWand a y z
  | Sum.inr b => Eval.evaluateWand b y z

partial def evalSumR {α β γ: Type} [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ] [Eval β γ] (x : Sum α β) (y : hprop γ) : StateRefT (hState γ) TacticM Unit :=
  match x with
  | Sum.inl a => Eval.evaluateR a y
  | Sum.inr b => Eval.evaluateR b y

partial def evalSumLR {α β γ: Type} [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ] [Eval β γ] (x : Sum α β) (y : hprop γ) : StateRefT (hState γ) TacticM Bool :=
  match x with
  | Sum.inl a => Eval.evaluateLR a y
  | Sum.inr b => Eval.evaluateLR b y

instance {α β : Type} [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ] [Eval α γ]  [Eval β γ] : Eval (Sum α β) γ where
  evaluate x y := evalSum x y
  evaluateWand x y z := evalSumWand x y z
  evaluateR x y := evalSumR x y
  evaluateLR x y := evalSumLR x y




def helper (e : Expr) (name : Name) (_isForall := false): TacticM Expr := withMainContext do
  let mvarId ← getMainGoal
  mvarId.withContext do
     let p ← mkSorry e (synthetic := true)
     let (p', mvarIdNew) ← MVarId.intro1P $ ← mvarId.assert name e p
     replaceMainGoal [mvarIdNew]
     --if ¬isForall then
      --revExt.modifySSR (Lean.mkIdent name :: ·)
     Pure.pure (mkFVar p')


/-

 ####################
 Proof reconstruction
 ####################



-/

section ProofReconstruction

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

variable {PROP : Type*} [Iris.BI PROP] [BIAffine PROP]

def sep : List PROP → PROP
| [] => emp
| [x] => x
| x :: xs => Iris.BI.sep x (sep xs)

omit [BIAffine PROP] in
lemma j (H1 H2 _H3 : PROP) : (sep [H1, H2] ⊢ H1) = (H1 ∗ H2 ⊢ H1) :=
by
  rfl

lemma sep_unfold {x : PROP} {xs : List PROP} : _root_.sep (x :: xs) ⊣⊢ Iris.BI.sep x (_root_.sep xs) :=
by
  cases xs
  {
    simp[_root_.sep]
    constructor
    {
      iintro a
      isplit
      { iassumption }
      ipureintro
      apply True.intro
    }
    {
      iintro ⟨a,b⟩
      iassumption
    }
  }
  {
    simp[_root_.sep]
  }


partial def toSep (e : Expr) (prop : Option Expr) (isFromGo := false) : MetaM Expr := do
  match_expr e with
  | Iris.BI.BIBase.sep _ _ h₁ h₂ => mkAppM ``_root_.sep #[ ←mkAppM ``List.append #[(←go h₁), (←go h₂)]]
  | Iris.BI.BIBase.wand _ _ h₁ h₂ =>
    let lstNil ← mkAppOptM ``List.nil #[prop]
    mkAppM ``_root_.sep #[ ←mkAppM ``List.cons #[←(mkAppM ``Iris.BI.BIBase.wand #[←toSep h₁ prop, ←toSep h₂ prop]), lstNil]]
  | Iris.BI.BIBase.exists _ _ _  j =>
    match j.consumeMData with
    | lam n tp bd binderInfo =>
    let lstNil ← mkAppOptM ``List.nil #[prop]
    mkAppM ``_root_.sep #[ ←mkAppM ``List.cons #[←mkAppM ``Iris.BI.BIBase.exists #[Lean.mkLambda n binderInfo tp (←(toSep bd prop))], lstNil]]
    | _ => panic! s!"{j} is not a valid existential quantifier"
  | Iris.BI.BIBase.forall _ _ _  j =>
    match j.consumeMData with
    | lam n tp bd binderInfo =>
    let lstNil ← mkAppOptM ``List.nil #[prop]
    mkAppM ``_root_.sep #[ ←mkAppM ``List.cons #[←mkAppM ``Iris.BI.BIBase.forall #[Lean.mkLambda n binderInfo tp (←(toSep bd prop))], lstNil]]
    | _ => panic! s!"{j} is not a valid universal quantifier"
  | _ =>
    let .false := isFromGo | return e
    let lstNil ← mkAppOptM ``List.nil #[prop]
    mkAppM ``_root_.sep #[ ←mkAppM ``List.cons #[e, lstNil]]
  where
go (e : Expr) : MetaM Expr := do
  match_expr e with
  | Iris.BI.BIBase.sep _ _ h₁ h₂ =>  mkAppM ``List.append #[←(go h₁), ←(go h₂)]
  | _ =>
    let lstNil ← mkAppOptM ``List.nil #[prop]
    mkAppM ``List.cons #[←toSep e prop (isFromGo := true), lstNil]

elab "sep_norm" : tactic => do
 withMainContext do
    let target :=  (← getMainTarget).consumeMData
    let some (propType,_, Q, R) := target.app4? ``Iris.BI.BIBase.Entails | throwError m!"{ target } not a xsimp goal"
    let prop := some propType
    let eqQ ← mkEq (←mkAppOptM ``Iris.BI.BIBase.Entails #[prop, none, (←toSep Q prop), (←toSep R prop)]) target
    let mvarId ← getMainGoal

    let nameQ ← Lean.Meta.getUnusedUserName `hQ

    mvarId.withContext do
      let pQ ← mkFreshExprMVar eqQ
      let mvarIdQ ← mvarId.assert nameQ eqQ pQ
      replaceMainGoal [pQ.mvarId!,mvarIdQ]
    {|
      focus
        try simp[Iris.BI.sep_assoc, sep]
        try rfl

      intro sep_norm_eq
      rewrite [←sep_norm_eq]  -- port: was `rw`; its closing `rfl` now solves `H ⊢ H` (Entails.rfl became @[refl]) and the next step failed
      clear sep_norm_eq
      try simp only [List.append]
    |}





lemma init_proof_reconstruction (hl hr : PROP): (sep [] ∗ sep [] ∗ hl  ==> sep [] ∗ sep [] ∗ hr) → (hl ==> hr) :=
by
   simp[_root_.sep]
   intro H
   apply @Iris.BI.BIBase.Entails.trans (Q := (iprop(emp ∗ emp ∗ hr)))
   apply @Iris.BI.BIBase.Entails.trans (Q := iprop(emp ∗ emp ∗ hl))
   iintro a
   isplit
   ipureintro
   apply True.intro
   isplit
   ipureintro
   apply True.intro
   iassumption
   apply H
   iintro ⟨a,b,c⟩
   iassumption

lemma close_proof_reconstruction (hl hr : PROP) :
  (hl ==> hr) → (hl ∗ sep [] ∗ sep [] ==> sep [] ∗ sep [] ∗ hr) :=
by
  simp[_root_.sep]
  intro H
  iintro ⟨h, _, _⟩
  isplitl []
  iempintro
  isplitl []
  iempintro
  iapply H
  iassumption


/-  ========LHS=========   -/


lemma emp_left (hla hlw hr : PROP) (l' : List PROP) :
(hla ∗ hlw ∗ sep l'  ==> hr) → hla ∗ hlw ∗ sep (emp::l') ==> hr :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hla ∗ hlw ∗ sep l'))
  apply @Iris.BI.sep_mono
  iintro a
  iassumption
  apply @Iris.BI.sep_mono
  iintro a
  iassumption
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(emp ∗ _root_.sep l'))
  apply BiEntails.mp sep_unfold
  iintro ⟨a,b⟩
  iassumption
  apply H






-- pure_left skipped: pure not supported in this instantiation


lemma unpack_sep'' {ll l': List PROP}:
sep ll ∗ sep l' ⊣⊢ sep (ll ++ l') :=
by
  induction ll with
  | nil =>
    rw[_root_.sep]
    simp
    constructor
    iintro ⟨a,b⟩
    iassumption
    iintro a
    isplit
    ipureintro
    apply True.intro
    iassumption
  | cons y ys ih =>
    let ⟨ih_1, ih_2⟩ := ih
    constructor
    { simp
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop((y ∗sep (ys)) ∗ sep l'))
      apply @Iris.BI.sep_mono
      apply BiEntails.mp sep_unfold
      iintro a
      iassumption
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop(y ∗sep (ys ++ l')))
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop(y ∗ (_root_.sep ys ∗ _root_.sep l')))
      apply BiEntails.mp Iris.BI.sep_assoc
      apply @Iris.BI.sep_mono
      iintro a
      iassumption
      apply ih_1
      apply BiEntails.mpr sep_unfold }
    { simp
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop(y ∗sep (ys ++ l')))
      apply BiEntails.mp sep_unfold
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop(y ∗ (_root_.sep ys ∗ _root_.sep l')))
      apply @Iris.BI.sep_mono
      iintro a
      iassumption
      apply ih_2
      apply @Iris.BI.BIBase.Entails.trans (Q := iprop((y ∗ _root_.sep ys) ∗ _root_.sep l'))
      apply BiEntails.mpr Iris.BI.sep_assoc
      apply @Iris.BI.sep_mono
      apply BiEntails.mpr sep_unfold
      iintro a
      iassumption }



lemma unpack_sep {ll l': List PROP}:
  sep (l' ++ ll) ⊣⊢ sep (sep l' :: ll) :=
by
  constructor
  { apply @Iris.BI.BIBase.Entails.trans (Q := iprop(sep l' ∗ sep ll))
    apply BiEntails.mpr unpack_sep''
    apply BiEntails.mpr sep_unfold }
  { apply @Iris.BI.BIBase.Entails.trans (Q := iprop(sep l' ∗ sep ll))
    apply BiEntails.mp sep_unfold
    apply BiEntails.mp unpack_sep'' }



lemma exists_left {j : α → PROP} (hla hlw hr : PROP) (ll: List PROP):
  (∀ x, hla ∗ hlw ∗ sep ((j x) :: ll) ==> hr)  →
  hla ∗ hlw ∗ sep ((«exists» j) :: ll) ==> hr :=
by
    intro H
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hla ∗ hlw ∗ («exists» j) ∗ sep ll))
    apply @Iris.BI.sep_mono
    iintro a
    iassumption
    apply @Iris.BI.sep_mono
    iintro a
    iassumption
    apply BiEntails.mp sep_unfold
    iintro ⟨a,b,c, d⟩
    icases c with ⟨%x, _HΦ⟩
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((hla ∗ hlw) ∗ (j x) ∗ _root_.sep (ll)))
    iintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    isplitl [a b]
    isplitl [a]
    iassumption
    iassumption
    isplitl [d]
    iassumption
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hla ∗ hlw ∗ _root_.sep (j x :: ll)))
    iintro ⟨⟨a,b⟩,c,d⟩
    isplitl [a]
    iexact a
    isplitl [b]
    iexact b
    istop
    apply BiEntails.mpr sep_unfold
    apply H

lemma unpack_sep_left_entails {j : α → PROP} (hla hlw hr : PROP) (ll: List PROP):
 (hla ∗ hlw ∗ sep (l' ++ ll) ==> hr) → (hla ∗ hlw ∗ sep (sep l' :: ll) ==> hr)
:=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hla ∗ hlw ∗ _root_.sep (l' ++ ll)))
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [b]
  iassumption
  istop
  apply BiEntails.mpr unpack_sep
  apply H

elab "apply_exists_left" x:ident : tactic => do
      revExt.modifySSR (x :: ·)
      {| apply exists_left; intro $x:term; try apply unpack_sep_left_entails|}


lemma acc_wand_left {x : PROP} (hla hr : PROP) (ll l': List PROP) :
  (hla ∗ sep (x :: l') ∗ sep ll ⊢ hr)  →
  hla ∗ sep l' ∗ sep (x :: ll) ==> hr :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hla ∗ sep (x :: l') ∗ sep ll))
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  istop
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( _root_.sep l' ∗ x ∗_root_.sep (ll)))
  iintro ⟨a,b⟩
  isplitl [a]
  iexact a
  istop
  apply BiEntails.mp sep_unfold
  iintro ⟨a,b,c⟩
  isplitl [a b]
  istop
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(x ∗ _root_.sep l'))
  iintro ⟨a,b⟩
  isplitl [b]
  iexact b
  iexact a
  apply BiEntails.mpr sep_unfold
  iexact c
  apply H

lemma acc_other_left (hlw hr : PROP) (ll l': List PROP) :
   (sep (x :: l') ∗ hlw ∗ sep ll ==> hr)  →
   sep l' ∗ hlw ∗ sep (x :: ll) ==> hr :=
by
  intro H

  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (x :: l') ∗ hlw ∗ _root_.sep ll ))
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (l') ∗ hlw ∗ x ∗  _root_.sep ll ))
  iintro ⟨a,b,c⟩
  isplitl [a]
  iexact a
  isplitl [b]
  iexact b
  istop
  apply BiEntails.mp sep_unfold
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(x ∗ _root_.sep (l') ∗ hlw ∗  _root_.sep ll ))
  iintro ⟨a,b,c,d⟩
  isplitl [c]
  iexact c
  isplitl [a]
  iexact a
  isplitl [b]
  iexact b
  iassumption
  iintro ⟨a,b,c,d⟩
  isplitl [a b]
  istop
  apply BiEntails.mpr sep_unfold
  isplitl [c]
  iexact c
  iassumption
  apply H



lemma keep_wand_left (hlt hr : PROP) (ll l': List PROP) :
   (sep (x :: l') ∗ sep ll ∗ hlt ==> hr)  →
   sep l' ∗ sep (x :: ll) ∗ hlt ==> hr :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hlt ∗ _root_.sep (x :: l') ∗ _root_.sep ll ))
  iintro ⟨a,b,c⟩
  isplitl [c]
  iexact c
  istop
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep l' ∗ x∗ _root_.sep (ll)))
  iintro ⟨a,b⟩
  isplitl [a]
  iexact a
  istop
  apply BiEntails.mp sep_unfold
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (ll) ∗ x ∗ _root_.sep l'))
  iintro ⟨a,b,c⟩
  isplitl [c]
  iexact c
  isplitl [b]
  iexact b
  iassumption
  iintro ⟨a,b,c⟩
  isplitl [b c]
  istop
  apply BiEntails.mpr sep_unfold
  iassumption
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (x :: l') ∗ _root_.sep ll ∗ hlt ))
  iintro ⟨a,b,c⟩
  isplitl [b]
  iexact b
  isplitl [c]
  iexact c
  iassumption
  apply H


lemma helper_emp_wand (H : PROP) : (emp -∗ H) ⊢ H :=
by
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ (emp -∗ H)))
  iintro a
  isplit
  ipureintro
  apply True.intro
  iassumption
  iintro ⟨a,b⟩
  ihave c := b $$ a
  iassumption


lemma hwand_nil_left (hla hr : PROP) (l' b ll : List PROP) :
  (hla ∗ sep l' ∗ sep (b ++ ll) ==> hr)  →
  hla ∗  sep (iprop(sep ([] : List PROP) -∗ sep b) :: l') ∗ sep ll ==> hr  :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hla ∗ sep l' ∗ sep (b ++ ll) ))
  simp[_root_.sep ]
  apply @Iris.BI.sep_mono
  iintro a
  iexact a
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( (iprop(emp -∗ _root_.sep b) ∗ sep l') ∗ sep (ll) ))
  iintro ⟨a,b⟩
  isplitl [a]
  istop
  apply BiEntails.mp sep_unfold
  iassumption

  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(  (_root_.sep l' ∗ _root_.sep (b)) ∗ _root_.sep ll))
  apply @Iris.BI.sep_mono
  iintro ⟨a,b⟩
  isplitl [b]
  iassumption
  istop
  apply helper_emp_wand
  iintro a
  iassumption
  iintro ⟨⟨a,b⟩,c⟩
  isplitl [a]
  iassumption
  istop
  apply BiEntails.mp unpack_sep''
  apply H

lemma hwand_emp_left (hla hr : PROP) (l' b ll : List PROP) :
  (hla ∗ sep l' ∗ sep (b ++ ll) ==> hr)  →
  hla ∗  sep (iprop(sep [(emp : PROP)] -∗ sep b) :: l') ∗ sep ll ==> hr  :=
by
  intro H
  simp[_root_.sep ]
  apply hwand_nil_left
  apply H


lemma list_represent {α : Type*} (ll : List α) (i :ℕ) :
 ll = List.take i ll ++ ll[i]?.toList ++ List.drop (i + 1) ll :=
by
  simp[←List.drop_eq_getElem?_toList_append, List.take_append_drop ]



lemma hwand_process_cancel_left (i j : ℕ ) (ll l' lr : List PROP) (hs : List PROP) (hlt H : PROP) : (ll[i]? = l'[j]?) →
 (sep (l'.eraseIdx j) ∗ sep (iprop(sep (ll.eraseIdx i) -∗ sep lr) :: hs) ∗ hlt ==> H) →
 (sep l' ∗ sep (iprop(sep ll -∗ sep lr) :: hs) ∗ hlt  ==> H) :=
  by
    intro Heq HH
    rw[list_represent ll i]
    rw[list_represent l' j]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (List.take j l' ++ List.drop (j + 1) l') ∗
    _root_.sep (iprop(_root_.sep (List.take i ll ++ List.drop (i + 1) ll) -∗ _root_.sep lr) :: hs) ∗ hlt ))
    rewrite (occs := .pos [1]) [List.append_assoc]
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(((_root_.sep (List.take j l') ∗ _root_.sep (l'[j]?.toList ++ List.drop (j + 1) l')) ∗
    iprop(_root_.sep (List.take i ll ++ ll[i]?.toList ++ List.drop (i + 1) ll) -∗ _root_.sep lr) ∗ _root_.sep (hs)) ∗
      hlt))
    iintro ⟨a,b,c⟩
    isplitl [a b]
    isplitl [a]
    istop
    apply BiEntails.mpr unpack_sep''
    apply BiEntails.mp sep_unfold
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(((_root_.sep (List.take j l') ∗ _root_.sep (l'[j]?.toList) ∗ _root_.sep (List.drop (j + 1) l')) ∗
    iprop(_root_.sep (List.take i ll ++ ll[i]?.toList ++ List.drop (i + 1) ll) -∗ _root_.sep lr) ∗ _root_.sep (hs)) ∗
      hlt))
    iintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    isplitl [a b c]
    isplitl [a b]
    isplitl [a]
    iexact a
    istop
    apply BiEntails.mpr unpack_sep''
    iassumption
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(((_root_.sep (List.take j l') ∗ _root_.sep (List.drop (j + 1) l')) ∗ _root_.sep l'[j]?.toList ∗
      (_root_.sep (List.take i ll ++ ll[i]?.toList ++ List.drop (i + 1) ll) -∗ _root_.sep lr) ∗ _root_.sep hs) ∗
    hlt))
    iintro ⟨⟨⟨a,⟨b1,b2⟩⟩,c⟩,d⟩
    isplitl [a b1 b2 c]
    isplitl [a b2]
    isplitl [a]
    iassumption
    iassumption
    isplitl [b1]
    iassumption
    iassumption
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(((_root_.sep (List.take j l' ++ List.drop (j + 1) l')) ∗ _root_.sep l'[j]?.toList ∗
      (_root_.sep (List.take i ll ++ ll[i]?.toList ++ List.drop (i + 1) ll) -∗ _root_.sep lr) ∗ _root_.sep hs) ∗
    hlt))
    iintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩
    isplitl [a b c d]
    isplitl [a b]
    istop
    apply BiEntails.mp unpack_sep''
    isplitl [c]
    iassumption
    iassumption
    iassumption
    iintro ⟨⟨a,c⟩,b⟩
    isplitl [a]
    iassumption
    isplitl [c]
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep l'[j]?.toList ∗
    ((_root_.sep (List.take i ll) ∗  _root_.sep (ll[i]?.toList)∗_root_.sep (List.drop (i + 1) ll)) -∗ _root_.sep lr) ∗ _root_.sep hs))
    rewrite (occs := .pos [1]) [List.append_assoc]
    iintro ⟨a,c,d⟩
    isplitl [a]
    iassumption
    isplitl [c]
    istop
    apply @Iris.BI.wand_mono_left
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (List.take i ll) ∗ _root_.sep (ll[i]?.toList ++ List.drop (i + 1) ll)))
    apply @Iris.BI.sep_mono
    iintro a
    iassumption
    apply BiEntails.mp unpack_sep''
    apply BiEntails.mp unpack_sep''
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop(  (_root_.sep (List.take i ll ++ List.drop (i + 1) ll) -∗ _root_.sep lr) ∗ _root_.sep (hs))))
    iintro ⟨a,b,c⟩
    isplitl [a b]
    istop
    apply @Iris.BI.wand_intro
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop( (_root_.sep (List.take i ll ++l'[j]?.toList++ List.drop (i + 1) ll)  ∗
      (_root_.sep (List.take i ll) ∗ _root_.sep ll[i]?.toList ∗ _root_.sep (List.drop (i + 1) ll) -∗ _root_.sep lr)) )))
    iintro ⟨⟨a,b⟩,c⟩
    isplitl [a c]
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop( _root_.sep l'[j]?.toList ∗ _root_.sep (List.take i ll) ∗ _root_.sep (List.drop (i + 1) ll))))
    iintro ⟨a,b⟩
    isplitl [a]
    iassumption
    istop
    apply BiEntails.mpr unpack_sep''
    simp
    rewrite (occs := .pos [1]) [←List.append_assoc]
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop(_root_.sep (List.take i ll ++ l'[j]?.toList) ∗ _root_.sep (List.drop (i + 1) ll))))
    iintro ⟨a,b,c⟩
    isplitl [a b]
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop(_root_.sep (List.take i ll) ∗ _root_.sep l'[j]?.toList)))
    iintro ⟨a,b⟩
    isplitl [b]
    iassumption
    iassumption
    apply BiEntails.mp unpack_sep''
    iassumption
    apply BiEntails.mp unpack_sep''
    iassumption
    simp[Heq, List.append_assoc]
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop( (_root_.sep (List.take i ll) ∗  _root_.sep (l'[j]?.toList ++ List.drop (i + 1) ll)) ∗
    (_root_.sep (List.take i ll) ∗ _root_.sep l'[j]?.toList ∗ _root_.sep (List.drop (i + 1) ll) -∗ _root_.sep lr) )))
    iintro ⟨a,b⟩
    isplitl [a]
    istop
    apply BiEntails.mpr unpack_sep''
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := (iprop( (_root_.sep (List.take i ll) ∗  _root_.sep (l'[j]?.toList) ∗ _root_.sep (List.drop (i + 1) ll)) ∗
    (_root_.sep (List.take i ll) ∗ _root_.sep l'[j]?.toList ∗ _root_.sep (List.drop (i + 1) ll) -∗ _root_.sep lr) )))
    iintro ⟨⟨a,b⟩, c⟩
    isplitl [a b]
    isplitl [a]
    iassumption
    istop
    apply BiEntails.mpr unpack_sep''
    iassumption
    iintro ⟨a,b⟩
    ihave c := b $$ a
    iassumption
    iassumption
    apply BiEntails.mpr sep_unfold
    iassumption
    apply HH


lemma hwand_process_emp_left (i: ℕ) (ll : List PROP) (H : PROP) : (ll[i]? =  some emp) →
 (hla ∗ sep (iprop(sep (ll.eraseIdx i) -∗ sep lr) :: hs) ∗ hlt ==> H) →
 (hla ∗ sep (iprop(sep ll -∗ sep lr) :: hs) ∗ hlt  ==> H) :=
  by
    intro Heq HH
    rw[list_represent ll i]
    simp[List.eraseIdx_eq_take_drop_succ] at HH
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hla ∗ _root_.sep (iprop(_root_.sep (List.take i ll ++ List.drop (i + 1) ll) -∗ _root_.sep lr) :: hs) ∗ hlt))
    iintro ⟨a,b,c⟩
    isplitl [a]
    iassumption
    isplitl [b]
    istop
    simp[Heq]
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((iprop(_root_.sep (List.take i ll ++ List.drop (i + 1) ll) -∗ _root_.sep lr)) ∗ _root_.sep hs))
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((iprop(_root_.sep (List.take i ll ++ iprop(emp) :: List.drop (i + 1) ll) -∗ _root_.sep lr)) ∗ _root_.sep hs))
    apply BiEntails.mp sep_unfold
    iintro ⟨a,b⟩
    isplitl [a]
    istop
    apply @Iris.BI.wand_mono_left
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (List.take i ll) ∗  _root_.sep (List.drop (i + 1) ll) ))
    apply BiEntails.mpr unpack_sep''
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (List.take i ll) ∗  _root_.sep (iprop(emp) :: List.drop (i + 1) ll) ))
    iintro ⟨a,b⟩
    isplitl [a]
    iassumption
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(emp ∗ _root_.sep (List.drop (i + 1) ll) ))
    iintro a
    isplitr
    iempintro
    iassumption
    apply BiEntails.mpr sep_unfold
    apply BiEntails.mp unpack_sep''
    iassumption
    apply BiEntails.mpr sep_unfold
    iassumption
    apply HH



lemma hwand_move_empty_left (l' l'': List PROP) (H : PROP) :
 (sep [] ∗ sep hs ∗ sep (l' ++ lr ++ l'') ==> H) →
 (sep l' ∗ sep (iprop(sep [] -∗ sep lr) :: hs) ∗ sep l'' ==> H) :=
  by
    simp[_root_.sep]
    intro HH
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ _root_.sep hs ∗ _root_.sep (l' ++ (lr ++ l'')) ))
    iintro a
    isplit
    ipureintro
    apply True.intro
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗_root_.sep l' ∗ (iprop(emp -∗ _root_.sep lr) ∗ _root_.sep (hs)) ∗ _root_.sep l'' ))
    iintro ⟨a,b,c⟩
    isplit
    ipureintro
    apply True.intro
    isplitl [a]
    iassumption
    isplitl [b]
    istop
    apply BiEntails.mp sep_unfold
    iassumption
    iintro ⟨emp, a,⟨b,c⟩,d⟩
    isplitl [c]
    iassumption
    ihave c := b $$ emp
    ispecialize d
    istop
    simp[←List.append_assoc]
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( (_root_.sep (l' ++ lr)) ∗ _root_.sep l'' ))
    iintro ⟨a,b⟩
    isplitl [a]
    istop
    apply BiEntails.mp unpack_sep''
    iassumption
    apply BiEntails.mp unpack_sep''
    apply HH

/- ========== RHS ========= -/

lemma emp_right (hl hra hrg : PROP) (l' : List PROP) :
  (hl ==> hra ∗ hrg ∗ sep l') → hl ==> hra ∗ hrg ∗ sep (emp :: l') :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hra ∗ hrg ∗ sep l' ))
  apply H
  iintro ⟨a,b,c⟩
  isplitl [a]
  iexact a
  isplitl [b]
  iexact b
  istop
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ sep l' ))
  iintro a
  isplit
  ipureintro
  apply True.intro
  iexact a
  apply BiEntails.mpr sep_unfold


-- pure_right skipped: pure not supported in this instantiation


lemma hwand_same_right (hl hra hrg : PROP) (l' : List PROP) :
  (hl ==> hra ∗ hrg ∗ sep l') →
  hl ==> hra ∗ hrg ∗ sep (iprop(h -∗ h) :: l') :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hra ∗ hrg ∗ _root_.sep l'))
  apply H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hra ∗ hrg ∗ iprop(h -∗ h) ∗ _root_.sep l'))
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [b]
  iassumption
  isplitl []
  apply @Iris.BI.wand_rfl
  iassumption
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [b]
  iassumption
  istop
  apply BiEntails.mpr sep_unfold



lemma keep_right (hl hrg : PROP) (l' ll : List PROP) :
  (hl ==> sep (h :: ll) ∗ hrg ∗ sep l') →
  hl ==> sep ll ∗ hrg ∗ sep (h :: l') :=
by
  intro H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(sep (h :: ll) ∗ hrg ∗ sep l'))
  apply H
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop((h ∗ sep (ll)) ∗ hrg ∗ sep l'))
  iintro ⟨a,b,c⟩
  isplitl [a]
  istop
  apply BiEntails.mp sep_unfold
  isplitl [b]
  iassumption
  iassumption
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(sep (ll) ∗ hrg ∗ (h ∗ sep l')))
  iintro ⟨⟨a,b⟩,c,d⟩
  isplitl [b]
  iassumption
  isplitl [c]
  iassumption
  isplitl [a]
  iassumption
  iassumption
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [b]
  iassumption
  istop
  apply BiEntails.mpr sep_unfold



lemma process_cancel_right_generalized (i j : ℕ ) (ll l' : List PROP)  : (ll[i]? = l'[j]?) →
 ( sep (l'.eraseIdx j) ∗ hlw ∗ hlt  ==> hra ∗ hrg ∗(sep (ll.eraseIdx i))) →
 ( sep l' ∗ hlw ∗ hlt ==> hra ∗ hrg ∗ sep ll) :=
  by
    intro Heq H
    rw[list_represent ll i]
    rw[list_represent l' j]
    simp[List.eraseIdx_eq_take_drop_succ] at H
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((_root_.sep (List.take j l') ∗ _root_.sep (l'[j]?.toList) ∗ _root_.sep (List.drop (j + 1) l')) ∗ hlw ∗ hlt ))
    apply @Iris.BI.sep_mono
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(((_root_.sep (List.take j l') ∗ _root_.sep (l'[j]?.toList ++ List.drop (j + 1) l')))))
    simp[List.append_assoc]
    apply BiEntails.mpr unpack_sep''
    iintro ⟨a,b⟩
    isplitl [a]
    iassumption
    istop
    apply BiEntails.mpr unpack_sep''
    iintro ⟨a,b⟩
    isplitl [a]
    iassumption
    iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((( hra ∗ hrg ∗ _root_.sep (List.take i ll) ∗  _root_.sep ll[i]?.toList ∗ _root_.sep (List.drop (i + 1) ll)))))
    simp[Heq]
    iintro ⟨⟨a,b,c⟩,d⟩
    ispecialize b
    istop
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((( ((_root_.sep (List.take j l' ++ List.drop (j + 1) l')) ∗ hlw ∗ hlt) ∗ _root_.sep l'[j]?.toList))))
    apply @Iris.BI.sep_mono
    apply @Iris.BI.sep_mono
    apply BiEntails.mp unpack_sep''
    iintro a; iassumption
    iintro a; iassumption
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop((hra ∗ hrg ∗ _root_.sep (List.take i ll) ∗ _root_.sep (List.drop (i + 1) ll)) ∗ _root_.sep l'[j]?.toList))
    apply @Iris.BI.sep_mono
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hra ∗ hrg ∗ _root_.sep (List.take i ll ++ List.drop (i + 1) ll)))
    apply H
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply BiEntails.mpr unpack_sep''
    iintro _; iassumption
    iintro ⟨⟨a,b,c,d⟩,e⟩
    isplitl [a]
    iassumption
    isplitl [b]
    iassumption
    isplitl [c]
    iassumption
    isplitl [e]
    iassumption
    iassumption
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    simp[List.append_assoc]
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (List.take i ll) ∗ _root_.sep (ll[i]?.toList ++ List.drop (i + 1) ll)))
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply BiEntails.mp unpack_sep''
    apply BiEntails.mp unpack_sep''

lemma process_cancel_right (i j : ℕ ) (ll l' : List PROP)  : (ll[i]? = l'[j]?) →
 ( sep (l'.eraseIdx j) ∗ sep [] ∗ sep []  ==> hra ∗ hrg ∗(sep (ll.eraseIdx i))) →
 ( sep l' ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep ll) :=
  by
    apply process_cancel_right_generalized

lemma process_cancel_right_ (j : ℕ ) (ll l' : List PROP)  : (some h = l'[j]?) →
 ( sep (l'.eraseIdx j) ∗ sep [] ∗ sep []  ==> hra ∗ hrg ∗ sep ll) →
 ( sep l' ∗ sep [] ∗ sep [] ==> hra ∗ hrg ∗ sep (h :: ll)) :=
  by
    intro Heq
    let ll' := h::ll
    have helper : ll'.eraseIdx 0 = ll :=
    by
      simp[List.eraseIdx_eq_take_drop_succ, ll']
    rewrite (occs := .pos [1]) [←helper]
    have helper1 :  l'[j]? = ll'[0]? := by simp [ll', ← Heq]  -- port: was `by aesop` (Aesop comes with Mathlib)
    apply process_cancel_right
    assumption


lemma hexists_right α (x : α) (hl hra hrg : PROP) (ll : List PROP) (j : α → PROP) :
  (hl ==> hra ∗  hrg ∗  sep (j x :: ll)) ->
  (hl ==> hra ∗  hrg ∗  sep ((«exists» j) :: ll)) :=
  by
    intro H
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hra ∗  hrg ∗  («exists» j) ∗ sep (ll)))
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hra ∗  hrg ∗  (j x) ∗ sep (ll)))
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hra ∗  hrg ∗  _root_.sep (j x :: ll)))
    apply H
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply BiEntails.mp sep_unfold
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply Iris.BI.sep_mono
    iintro a
    iexists x
    iassumption
    iintro a; iassumption
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply Iris.BI.sep_mono
    iintro a; iassumption
    apply BiEntails.mpr sep_unfold

elab "apply_exists_right" x:ident : tactic => withMainContext do
    let gs <- getUnsolvedGoals
    let [g, ex] <- gs[0]!.applyConst `hexists_right | throwError "eApplyAndName: should be two goals"
    let nm <- fresh (`xsimp ++ x.getId)
    ex.setTag nm.getId
    ex.setUserName nm.getId
    setGoals $ g :: gs.tail



lemma hwand_hfalse_left_right {Hla : PROP} {ll : List PROP} :
 Hla ∗ sep [] ∗ sep [] ==> sep [iprop(sep [iprop(⌜False⌝)] -∗ sep ll)] ∗ sep [] ∗ sep [] := by
  iintro ⟨a,b,c⟩
  simp[_root_.sep] at *
  isplitl [a]
  iintro aa
  iexfalso
  iassumption
  isplitl [b]
  iassumption
  iassumption

lemma hwand_left_right {l₁ l₂ ll : List PROP} :
  (sep [] ∗ sep [] ∗ sep (l₁ ++ ll) ==> sep [] ∗ sep [] ∗ sep l₂)->
  sep ll ∗ sep [] ∗ sep [] ==> sep [iprop(sep l₁ -∗ sep l₂)] ∗ sep [] ∗ sep [] := by
  simp[_root_.sep]
  intro H
  apply @Iris.BI.sep_mono
  apply @Iris.BI.wand_intro
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep (l₁ ++ ll)))
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop(_root_.sep l₁ ∗ _root_.sep ll))
  iintro ⟨a,b⟩; isplitl [b]; iassumption; iassumption
  apply BiEntails.mp unpack_sep''
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ emp ∗ _root_.sep (l₁++ ll) ))
  iintro a; isplitl []; iempintro; isplitl []; iempintro; iassumption
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ emp ∗ _root_.sep l₂ ))
  apply H
  iintro ⟨a,b,c⟩; iassumption
  iintro _; iassumption



lemma refl_left_right {h : PROP} : h ∗ sep [] ∗ sep [] ==> h ∗ sep [] ∗ sep [] :=
by
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [b]
  iassumption
  iassumption

lemma refl_middle_right {h : PROP} : sep [] ∗ h ∗ sep [] ==> sep [] ∗ sep [] ∗ h :=
by
  iintro ⟨a,b,c⟩
  isplitl [a]
  iassumption
  isplitl [c]
  iassumption
  iassumption

lemma refl_left_right' {A B : PROP} :(A ==> B) -> A ∗ sep [] ∗ sep [] ==> B ∗ sep [] ∗ sep [] :=
by
  intro _
  iintro ⟨a,b,c⟩
  isplitl [a]
  istop
  assumption
  isplitl [b]
  iassumption
  iassumption




lemma final_left_right {h : PROP} : h ==> h :=
  by
    iintro _

    iassumption


elab "apply_refl_left_right"  : tactic => withMainContext do
      withAssignableSyntheticOpaque {| try simp only [sep]
                                       try dsimp
                                       first | apply refl_left_right | apply refl_middle_right |}

lemma hforall_left_right {hla : PROP} {J : α → PROP} :
  (forall x, hla ∗ sep [] ∗ sep []   ==> sep [] ∗ sep [] ∗ sep [J x]) ->
  hla ∗ sep [] ∗ sep []  ==> sep [(«forall» J)] ∗ sep [] ∗ sep [] := by
  simp[_root_.sep]
  intro H
  apply @Iris.BI.sep_mono
  apply @Iris.BI.forall_intro
  intro x
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( hla ∗ emp ∗ emp ))
  iintro a
  isplitl [a]
  iassumption
  isplitl []
  iempintro
  iempintro
  apply @Iris.BI.BIBase.Entails.trans (Q := iprop( emp ∗ emp ∗ (J x) ))
  apply H
  iintro ⟨a,b,c⟩
  iassumption
  iintro _; iassumption




lemma unpack_sep_right_entails {hla hlw hlt hra hrg : PROP} :
(hla ∗ hlw ∗ hlt   ==> hra ∗ hrg ∗ sep (l' ++ ll)) → (hla ∗ hlw ∗ hlt   ==> hra ∗ hrg ∗ sep (sep l' :: ll)) := by
    intro H
    apply @Iris.BI.BIBase.Entails.trans (Q := iprop(hra ∗ hrg ∗ _root_.sep (l' ++ ll) ))
    apply H
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply @Iris.BI.sep_mono
    iintro _; iassumption
    apply BiEntails.mp unpack_sep

/- (hla ∗ hlw ∗ sep (l' ++ ll) ==> hr) → (hla ∗ hlw ∗ sep (sep l' :: ll) ==> hr)-/
lemma unpack_sep_left_right_entails {hla : PROP} {l' ll : List PROP} :
(hla ∗ sep [] ∗ sep []   ==> sep [] ∗ sep [] ∗ sep (l' ++ ll)) → (hla ∗ sep [] ∗ sep []   ==> sep [] ∗ sep [] ∗ sep (sep l' :: ll)) := by
    apply unpack_sep_right_entails


elab "apply_hforall_left_right" x:ident : tactic => do
      {| apply hforall_left_right; intro $x:term; try apply unpack_sep_left_right_entails |}



elab "apply_script" : tactic => do
  let some decl ← getDeclName? | throwError "error with lemma name"
  let script ← tacticScriptRef.get
  let some arr := script.get? decl |
    throwError "no recorded xsimp proof for {decl}; first run with `set_option hsimp.yolo true`"
  let some currentArray := (← currentPositionInTacticScriptRef.get).get? decl | throwError "current position error"

  trace[xsimp] m!" contains {arr[currentArray]! } "
  for tac in arr[currentArray]! do
      evalTactic tac
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl (currentArray + 1))


/-
macro "my_simp" : tactic => `(tactic|
(
  focus
      try rfl
      try simp only [List.eraseIdx, List.append]
      try (simp; rfl)
  try simp only [List.eraseIdx, List.append]
  )
)-/

macro "my_simp" : tactic => `(tactic|
(
  focus
      try rfl
      try simp only [List.eraseIdx, List.append]
      try (simp; rfl)
  try simp only [List.eraseIdx, List.append]
  )
)


macro "my_simp" : tactic => `(tactic|
(
  rfl; try simp only [List.eraseIdx]
  )
)

def hlt.set (newHLT : List (hprop α)) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with hlt := newHLT }

def hlw.set (newHLW : List (hprop α)) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with hlw := newHLW }

def hla.set (newHLA : List (hprop α)) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with hla := newHLA }

def hra.set (newHRA : List (hprop α)) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with hra := newHRA }

def hrt.set (newHRT : List (hprop α)) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with hrt := newHRT }

def tacticScript.push (script : Syntax) : StateRefT (hState α) TacticM Unit :=
  modify fun st => { st with tacticScript := st.tacticScript.push script }


instance [Embed TStar γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TEmp γ where
  evaluate x h:=
  do
    let hState ← MonadState.get
    hlt.set (hState.hlt.tail)
    tacticScript.push (← `(tacticSeq| apply emp_left))
  evaluateWand x h₁ h₂ :=
  do
    let hState ← MonadState.get
    hla.set hState.hla
    hlw.set hState.hlw
    hlt.set (h₂.toList ++ hState.hlt)
    tacticScript.push ((← `(tacticSeq| apply hwand_emp_left)))

  evaluateR x h :=
  do
    let hState ← MonadState.get
    let hs := hState.hrt.tail
    hrt.set hs
    tacticScript.push (← `(tacticSeq| apply emp_right))

  evaluateLR x h :=
  do
    tacticScript.push (← `(tacticSeq| try apply final_left_right))
    return true


-- Eval TPure: treat pure like atomic (pure extraction not supported)
instance [ToExprT γ] [Embed TAtomic γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TPure γ where
  evaluate x h :=
  do
    let hState ← MonadState.get
    hla.set (h :: hState.hla)
    hlt.set hState.hlt.tail
    tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
  evaluateWand x h₁ h₂ :=
  do
    let hState ← MonadState.get
    let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
    let hs := hState.hlw.tail
    let .some (newHla, j) ← findIdx hState.hla h₁
          |
            hla.set (h :: hState.hla)
            hlw.set hs
            tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
    hla.set []
    hlw.set hs;
    hlt.set (newHla ++ h₂.toList ++ hState.hlt);
    tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))
  evaluateR x h := do
    let hState ← MonadState.get
    let hs := hState.hrt.tail
    let e := x.e
    if e.isMVar then
      hra.set (h :: hState.hra)
      hrt.set hs
      tacticScript.push (← `(tacticSeq| apply keep_right))
    else
      let .some (hlaNew, i) ← findIdx hState.hla h
        |
          hra.set (h :: hState.hra)
          hrt.set hs
          tacticScript.push (← `(tacticSeq| apply keep_right))
      hla.set hlaNew
      hrt.set hs
      tacticScript.push (← `(tacticSeq| apply process_cancel_right_ $(Lean.Syntax.mkNumLit (toString i)) ; my_simp))
  evaluateLR x h := do
    tacticScript.push (← `(tacticSeq| try apply final_left_right))
    return true






instance [TIsDefEq γ γ] [Embed TEmp γ] [Embed TWand γ] [Embed TStar γ ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TStar γ where
   evaluate x h:= return ( )
   evaluateWand x h₁ h₂ :=
    do
        let hState ← MonadState.get
        let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
        let hs := hState.hlw.tail

        let mut l₁ := []
        let mut hlaCurrent := hState.hla
        let mut current : ℕ := 0

        let ll := h₁.toList

        for el in ll do
          if ←(hprop.isDefEq el (hprop.hop (Embed.inj TEmp.mk) [])) then tacticScript.push ((← `(tacticSeq| apply hwand_process_emp_left $(Lean.Syntax.mkNumLit (toString current)); my_simp))); continue
          let .some (hlaNew, j) ← findIdx hlaCurrent el  | l₁ := el :: l₁; current := current + 1
          hlaCurrent := hlaNew
          tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left $(Lean.Syntax.mkNumLit (toString current)) $(Lean.Syntax.mkNumLit (toString j)); my_simp)))
        l₁ := l₁.reverse
        match l₁ with
        | [] =>
          hla.set []
          hlw.set hs
          hlt.set (hlaCurrent ++ h₂.toList ++ hState.hlt)
          tacticScript.push ((← `(tacticSeq| apply hwand_move_empty_left)))
        | [x] =>
          hla.set ((.hop (Embed.inj TWand.mk) [x, h₂]) :: hlaCurrent)
          hlw.set hs
          tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
        | _ =>
          hla.set ((.hop (Embed.inj TWand.mk) [(hprop.hop (Embed.inj TStar.mk) l₁), h₂]) :: hlaCurrent)
          hlw.set hs
          tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
   evaluateR x h := do return ( )
   evaluateLR x h := do return true




instance [ToExprT γ][Embed TAtomic γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TAtomic γ where
   evaluate x h:=
   do
     let hState ← MonadState.get
     hla.set (h :: hState.hla)
     hlt.set hState.hlt.tail
     trace[xsimp] "atomic end"
     tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
   evaluateWand x h₁ h₂ :=
    do
      let hState ← MonadState.get
      let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
      let hs := hState.hlw.tail
      let .some (newHla, j) ← findIdx hState.hla h₁
            |
              hla.set (h :: hState.hla)
              hlw.set hs
              tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
      hla.set []
      hlw.set hs;
      hlt.set (newHla ++ h₂.toList ++ hState.hlt);
      tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))
   evaluateR x h := do
      let hState ← MonadState.get
      let hs := hState.hrt.tail
      let e := x.e

      if e.isMVar then
        hra.set (h :: hState.hra)
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply keep_right))
      else
        let .some (hlaNew, i) ← findIdx hState.hla h
          |
            hra.set (h :: hState.hra)
            hrt.set hs
            tacticScript.push (← `(tacticSeq| apply keep_right))
        hla.set hlaNew
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply process_cancel_right_ $(Lean.Syntax.mkNumLit (toString i)) ; my_simp))
   evaluateLR x h := do
    let hState ← MonadState.get
    trace[xsimp] "LR atomic"
    let e := x.e
    if e.isMVar then
      trace[xsimp] "Mvar"
      Lean.MVarId.assign e.mvarId! (←(hprop.hop (Embed.inj TStar.mk) hState.hla |>.toExpr))
      hla.set []
      hra.set []
      tacticScript.push (← `(tacticSeq| apply_refl_left_right))
    return true





def hprop.isPureFalse? [Embed TPure γ] (h₁ : hprop γ) : Bool :=
  match h₁ with
  | .hop op _  =>
    match matchExpr op with
    | some (TPure.mk e) => e.isConstOf ``False
    | _ => false


instance  [Embed TPure γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TWand γ where
   evaluate x h :=
   do
     let hState ← MonadState.get
     hlw.set (h :: hState.hlw)
     hlt.set hState.hlt.tail
     tacticScript.push ( (← `(tacticSeq| apply acc_wand_left)))
   evaluateWand x h₁ h₂ :=
    do
      let hState ← MonadState.get
      let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
      let hs := hState.hlw.tail
      let .some (newHla, j) ← findIdx hState.hla h₁
            |
              hla.set (h :: hState.hla)
              hlw.set hs
              tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
      hla.set []
      hlw.set hs;
      hlt.set (newHla ++ h₂.toList ++ hState.hlt);
      tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))
   evaluateR x h := do
      let hState ← MonadState.get
      let hs := hState.hrt.tail
      let (h₁, h₂) := match h with
        | .hop _ args => (args[0]!, args[1]!)

      if ← h₁.isDefEq h₂ then
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply hwand_same_right))
      else
        hra.set (h :: hState.hra)
        hrt.set hs
        tacticScript.push (← `(tacticSeq| apply keep_right))
   evaluateLR x h := do
        let hState ← MonadState.get
        let (h₁, h₂) := match h with
          | .hop _ args => (args[0]!, args[1]!)


        if h₁.isPureFalse? then
          hla.set []
          hra.set []
          tacticScript.push (← `(tacticSeq| apply hwand_hfalse_left_right))
          return true
        else
          hlt.set (h₁.toList ++ hState.hla)
          hla.set []
          hrt.set (h₂.toList)
          hra.set []
          tacticScript.push (← `(tacticSeq| apply hwand_left_right))
          return false

instance  [TInstantiate γ γ] [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [Inhabited γ] : Eval TExists γ where
   evaluate x h:=
   do
    let hState ← MonadState.get
    let new_name ← Lean.Meta.getUnusedUserName x.n
    let freshVar ← helper x.t new_name
    let arg := match h with
      | .hop op args => args[0]!
    let h' ← arg.instantiate freshVar


    hlt.set (h'.toList ++ hState.hlt.tail)
    tacticScript.push ((← `(tacticSeq| apply_exists_left $(Lean.mkIdent new_name))))
   evaluateWand x h₁ h₂ :=
    do
      let hState ← MonadState.get
      let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
      let hs := hState.hlw.tail
      let .some (newHla, j) ← findIdx hState.hla h₁
            |
              hla.set (h :: hState.hla)
              hlw.set hs
              tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
      hla.set []
      hlw.set hs;
      hlt.set (newHla ++ h₂.toList ++ hState.hlt);
      tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))
   evaluateR x h := do
      let hState ← MonadState.get
      let hs := hState.hrt.tail

      let name := x.n
      let tp := x.t
      let hp := match h with
        | .hop op args => args[0]!

      let mvarId ← getMainGoal
      let hints <- hintExt.getSSR
      match hints with
      | [] =>
        let p ← mvarId.withContext do mkFreshExprMVar tp
        hrt.set ((←hp.instantiate p).toList ++ hs)
        tacticScript.push (← `(tacticSeq| apply_exists_right $(Lean.mkIdent name)))
      | hint :: hints' =>
        hintExt.setSSR hints'
        match hint with
          | `(hint| ?) =>
            let p ← mvarId.withContext do mkFreshExprMVar tp
            hrt.set ((←hp.instantiate p).toList ++ hs)
            tacticScript.push (← `(tacticSeq| apply_exists_right $(Lean.mkIdent name)))
          | `(hint| $t:term) =>
            let tExpr ← Elab.Term.elabTerm t none
            hrt.set ((←hp.instantiate tExpr).toList ++ hs)
            tacticScript.push (← `(tacticSeq| apply hexists_right _ $t ))
          | _ => throwError "xsimp_r_hexists_apply_hints: @ unreachable"
   evaluateLR x h := do
      tacticScript.push (← `(tacticSeq| try apply final_left_right))
      return true

instance  [Embed TStar γ] [Embed TWand γ] [TIsDefEq γ γ] [TInstantiate γ γ] [Inhabited γ]: Eval TForall γ where
   evaluate x h:=
   do
     let hState ← MonadState.get
     hla.set (h :: hState.hla)
     hlt.set hState.hlt.tail
     trace[xsimp] "top end"
     tacticScript.push ((← `(tacticSeq| apply acc_other_left)))
   evaluateWand x h₁ h₂ :=
    do
      let hState ← MonadState.get
      let h := hprop.hop (Embed.inj (TWand.mk)) [h₁, h₂]
      let hs := hState.hlw.tail
      let .some (newHla, j) ← findIdx hState.hla h₁
            |
              hla.set (h :: hState.hla)
              hlw.set hs
              tacticScript.push ((← `(tacticSeq| apply keep_wand_left)))
      hla.set []
      hlw.set hs;
      hlt.set (newHla ++ h₂.toList ++ hState.hlt);
      tacticScript.push ((← `(tacticSeq| apply hwand_process_cancel_left 0 $(Lean.Syntax.mkNumLit (toString j)); my_simp; apply hwand_move_empty_left)))
   evaluateR x h := do
      let hState ← MonadState.get
      let hs := hState.hrt.tail

      let .some (hlaNew, i) ← findIdx hState.hla h
        |
          hra.set (h :: hState.hra)
          hrt.set hs
          tacticScript.push (← `(tacticSeq| apply keep_right))
      hla.set hlaNew
      hrt.set hs
      tacticScript.push (← `(tacticSeq| apply process_cancel_right 0 $(Lean.Syntax.mkNumLit (toString i)) ; my_simp))

      trace[xsimp] "RHS step"
   evaluateLR x h := do
      let n := x.n
      let tp := x.t
      let hp := match h with
        | .hop op args => args[0]!

      trace[xsimp] "forall"
      let new_name ← Lean.Meta.getUnusedUserName n
      let freshVar ← helper tp new_name (_isForall := true)
      let h' ← hp.instantiate freshVar
      hra.set []
      hrt.set h'.toList
      trace[xsimp] "forall end"
      tacticScript.push (← `(tacticSeq| apply_hforall_left_right $(Lean.mkIdent new_name)))
      return false


partial def hStateL  [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [Eval α α] [Embed TWand α] : StateRefT (hState α) TacticM Unit := do
  trace[xsimp] "LHS"
  let hState ← MonadState.get
  match hState.hlt with
  | h::hs =>
    match h with
    | .hop op _ =>
      Eval.evaluate op h
  | [] =>
    match hState.hlw with
    | h :: hs =>
      match h with
      | .hop op args =>
        match matchExpr op with
        | some TWand.mk =>
          let h₁ := args[0]!
          let h₂ := args[1]!
          match h₁ with
          | .hop op _ =>
            Eval.evaluateWand op h₁ h₂
            return ( )
        | _ => throwError "1xsimp_step_l: @ unreachable"
    | [] => return
  hStateL



partial def hStateR  [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [Eval α α] [Embed TWand α] : StateRefT (hState α) TacticM Unit := do
  let hState ← MonadState.get
  trace[xsimp] "RHS start"
  match hState.hlw, hState.hlt, hState.hrt with
  | [], [], h::hs =>
    match h with
    | .hop op _ =>
      Eval.evaluateR op h
  | [], [], []  => return
  | _,  _,  _   => throwError "r2:not implemented"
  trace[xsimp] "RHS end"
  hStateR


partial def hStateLR  [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [Eval α α] [Embed TWand α] : StateRefT (hState α) TacticM Bool := do
  trace[xsimp] "LR"
  let hState ← MonadState.get
  match hState.hra with
  | [] =>
    tacticScript.push (← `(tacticSeq| try apply final_left_right))
    return true
  | [h] =>
      match h with
      | .hop op _ =>
        Eval.evaluateLR op h
    | _ =>
        tacticScript.push (← `(tacticSeq| try apply final_left_right))
        return true


def addToHyp (expr : Expr) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let g ← goal.getType
  let g' := expr
  let hypType ← mkEq g' g
  let pfGoal ← mkFreshExprMVar hypType
  let hname ← mkFreshUserName `h
  let mvarId ← goal.assert hname hypType pfGoal
  replaceMainGoal  [pfGoal.mvarId!,mvarId]

open Lean Meta Elab.Tactic



#check Syntax

def hStateSteps [TIsDefEq α α] [TInstantiate α α] [Inhabited α] [Eval α α]  [Embed TWand α] : StateRefT (hState α) TacticM Unit := do
  let mut done? := false
  hStateL -- delete this
  while ¬ done? do
    hStateL
    hStateR
    done? <- hStateLR


def IsEmptyList (ll : List α) : Bool :=
  match ll with
  | [] => true
  | _  => false


partial def hMain (γ : Type) [TIsDefEq γ γ] [TInstantiate γ γ] [ToExprT γ] [Inhabited γ] [Eval γ γ] [Embed TForall γ] [Embed TExists γ] [Embed TAtomic γ] [Embed TPure γ] [Embed TEmp γ] [Embed TWand γ]  [Embed TStar γ] : TacticM Unit :=
 withMainContext do
  let m :hState γ ← getEntailment
  let (_, mNew) ← hStateSteps.run m

  let some decl ← getDeclName? | throwError "error with lemma name"
  tacticScriptRef.modify (fun m => m.insert decl ((m.getD decl #[]).push mNew.tacticScript))
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

  match mNew.hla, mNew.hlw, mNew.hlt, mNew.hra, mNew.hrt with
  | [], [], [], [], [] => addToHyp (Lean.mkConst ``True)
  | _, _, _, _, _ =>
    /-logInfo "________________________l+r_______________________"
    --logInfo "=======hla=========="
    --logInfo (printhprop (hprop.sep mNew.hla))
    --logInfo "=======hlw=========="
    --logInfo (printhprop (hprop.sep mNew.hlw))
    --logInfo "=======hlt=========="
    --logInfo (printhprop (hprop.sep mNew.hlt))

    --logInfo "=======hra=========="
    --logInfo (printhprop (hprop.sep mNew.hra))
    --logInfo "=======hrg=========="
    --logInfo (if mNew.hrg then "True" else "False")
    --logInfo "=======hrt=========="
    --logInfo (printhprop (hprop.sep mNew.hrt))-/



    let leftExpr ← hprop.hop (Embed.inj TStar.mk) (mNew.hla ++ mNew.hlt) |>.toExpr
    let rightExpr ← hprop.hop (Embed.inj TStar.mk) (mNew.hra ++ mNew.hrt) |>.toExpr
    let expr ← mkAppM ``Iris.BI.BIBase.Entails #[leftExpr, rightExpr]
    addToHyp expr




elab "hMain" : tactic => hMain (TStar ⊕ TWand ⊕ TPure ⊕ TEmp ⊕ TAtomic ⊕ TForall ⊕ TExists)


elab "rev_pure_hard" : tactic => do
  {| try subst_vars |}
  for n in <- revExt.getSSR do
    withMainContext do
    {| try revert $n:ident |}
  revExt.setSSR []


macro "hsimp" : tactic => `(tactic| (simp only [heapSimp]; try dsimp))

macro "hsimp'" : tactic => `(tactic|
(hMain; sorry; intro E; rw[←E]; clear E; rev_pure_hard))



elab "reverse_goals" : tactic => do
  let gs <- getUnsolvedGoals
  setGoals gs.reverse

macro "____new_xsimp" : tactic => `(tactic|
(hMain; sorry; intro E;rw[←E]; clear E; rev_pure_hard; (try apply True.intro); try hsimp))

macro "_xsimp_" : tactic =>`(tactic| (____new_xsimp; rotate_left))

elab "init_script" : tactic => do
    tacticScriptRef.set (∅)


elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

elab "rev_pure" : tactic => do
  {| try subst_vars |}
  for n in <- revExt.getSSR do
    withMainContext do
    {| try  revert $n:ident |}
  revExt.setSSR []

macro "__pr_xsimp" : tactic => `(tactic|
( sep_norm
  apply init_proof_reconstruction
  apply_script
  try apply close_proof_reconstruction
  try (simp only [sep, List.append, List.eraseIdx]; try apply refl_left_right'; try apply final_left_right)
  try rev_pure
  try hsimp ))

elab "xsimp'" : tactic => do
  let verify ← getBoolOption `hsimp.verify false
  if verify then
    throwError "`hsimp.verify` mode is not implemented in NWO_general"
  let yolo ← getBoolOption `hsimp.yolo false
  if yolo then
    {| ____new_xsimp; rotate_left |}
  else
    {| __pr_xsimp; rotate_left |}

set_option hsimp.yolo true
set_option Elab.async false

elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)


lemma xsimp_example_refl (H : PROP) : H ⊢ H := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_keep_left (H1 H2 : PROP) : H1 ∗ H2 ⊢ H1 := by
  test_mode_init_current_position
  xsimp'
  iintro _
  iempintro


lemma xsimp_example_keep_right (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 := by
  test_mode_init_current_position
  xsimp'
  iintro _
  iempintro


lemma xsimp_example_swap_pair (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 ∗ H1 := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_rotate_triple (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 ∗ H3 ∗ H1 := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_select_middle (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 := by
  test_mode_init_current_position
  xsimp'
  iintro _
  iempintro


lemma xsimp_example_select_ends (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H3 ∗ H1 := by
  test_mode_init_current_position
  xsimp'
  iintro _
  iempintro


lemma xsimp_example_apply_wand (H1 H2 : PROP) : (H1 -∗ H2) ∗ H1 ⊢ H2 := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_apply_wand_with_frame (H1 H2 H3 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ⊢ H3 ∗ H2 := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_apply_wand_keep_frame (H1 H2 H3 H4 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ⊢ H3 ∗ H2 ∗ H4 := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_emp_left (H : PROP) : emp ∗ H ⊢ H := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_emp_right (H : PROP) : H ∗ emp ⊢ H := by
  test_mode_init_current_position
  xsimp'


lemma xsimp_example_true_frame (H : PROP) : H ∗ True ⊢ H := by
  test_mode_init_current_position
  xsimp'
  iintro _
  iempintro


lemma xsimp_example_later_step (P : PROP) : □ ▷^[5] P ∗ ▷^[3] P ⊢ ▷^[4] P := by
  test_mode_init_current_position
  xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP1


lemma xsimp_example_ipm_mix (P : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ∗ □ ▷^[5] P ∗ ▷^[3] P ⊢ H3 ∗ H2 ∗ ▷^[4] P ∗ H4 := by
  test_mode_init_current_position
  xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP2


end ProofReconstruction
