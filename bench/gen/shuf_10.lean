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
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 : PROP) :
  H3 ∗ H6 ∗ H9 ∗ H4 ∗ H8 ∗ H5 ∗ H2 ∗ H10 ∗ H7 ∗ H1
  ⊢
  H3 ∗ H2 ∗ H5 ∗ H4 ∗ H9 ∗ H6 ∗ H8 ∗ H7 ∗ H1 ∗ H10 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => xsimp'
set_option hsimp.yolo false in
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 : PROP) :
  H3 ∗ H6 ∗ H9 ∗ H4 ∗ H8 ∗ H5 ∗ H2 ∗ H10 ∗ H7 ∗ H1
  ⊢
  H3 ∗ H2 ∗ H5 ∗ H4 ∗ H9 ∗ H6 ∗ H8 ∗ H7 ∗ H1 ∗ H10 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 : PROP) :
  H3 ∗ H6 ∗ H9 ∗ H4 ∗ H8 ∗ H5 ∗ H2 ∗ H10 ∗ H7 ∗ H1
  ⊢
  H3 ∗ H2 ∗ H5 ∗ H4 ∗ H9 ∗ H6 ∗ H8 ∗ H7 ∗ H1 ∗ H10 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_RAW2
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw2
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 : PROP) :
  H3 ∗ H6 ∗ H9 ∗ H4 ∗ H8 ∗ H5 ∗ H2 ∗ H10 ∗ H7 ∗ H1
  ⊢
  H3 ∗ H2 ∗ H5 ∗ H4 ∗ H9 ∗ H6 ∗ H8 ∗ H7 ∗ H1 ∗ H10 := by
  timed "tactic_us" => yolo_raw2
end B_RAW2

#print axioms B_PR.q
#raw_bench B_PR.q 5
#print axioms B_RAW.q
#raw_bench B_RAW.q 5
#print axioms B_RAW2.q
#raw_bench B_RAW2.q 5
