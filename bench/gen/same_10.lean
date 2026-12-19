import SPLean.Bench.Aligned
open Iris.BI hiding sep Embed
open YoloBench
universe u
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace B_YO
set_option hsimp.yolo true in
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
set_option hsimp.yolo true in
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (P : Nat → PROP) :
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9
  ⊢
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => xsimp'
set_option hsimp.yolo false in
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (P : Nat → PROP) :
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9
  ⊢
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (P : Nat → PROP) :
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9
  ⊢
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_RAW2
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw2
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (P : Nat → PROP) :
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9
  ⊢
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 := by
  timed "tactic_us" => yolo_raw2
end B_RAW2

#print axioms B_PR.q
#raw_bench B_PR.q 5
#print axioms B_RAW.q
#raw_bench B_RAW.q 5
#print axioms B_RAW2.q
#raw_bench B_RAW2.q 5
