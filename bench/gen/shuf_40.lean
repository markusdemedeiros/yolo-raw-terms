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
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 : PROP) :
  H10 ∗ H6 ∗ H1 ∗ H14 ∗ H9 ∗ H30 ∗ H36 ∗ H24 ∗ H32 ∗ H26 ∗
  H5 ∗ H27 ∗ H3 ∗ H11 ∗ H18 ∗ H37 ∗ H16 ∗ H35 ∗ H39 ∗ H22 ∗
  H20 ∗ H33 ∗ H31 ∗ H7 ∗ H34 ∗ H38 ∗ H21 ∗ H12 ∗ H40 ∗ H15 ∗
  H17 ∗ H2 ∗ H23 ∗ H29 ∗ H28 ∗ H4 ∗ H25 ∗ H13 ∗ H19 ∗ H8
  ⊢
  H7 ∗ H23 ∗ H19 ∗ H2 ∗ H25 ∗ H16 ∗ H13 ∗ H5 ∗ H8 ∗ H37 ∗
  H6 ∗ H12 ∗ H26 ∗ H34 ∗ H9 ∗ H40 ∗ H18 ∗ H36 ∗ H11 ∗ H32 ∗
  H35 ∗ H24 ∗ H22 ∗ H14 ∗ H3 ∗ H30 ∗ H33 ∗ H21 ∗ H31 ∗ H4 ∗
  H28 ∗ H10 ∗ H15 ∗ H20 ∗ H17 ∗ H38 ∗ H39 ∗ H1 ∗ H27 ∗ H29 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => xsimp'
set_option hsimp.yolo false in
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 : PROP) :
  H10 ∗ H6 ∗ H1 ∗ H14 ∗ H9 ∗ H30 ∗ H36 ∗ H24 ∗ H32 ∗ H26 ∗
  H5 ∗ H27 ∗ H3 ∗ H11 ∗ H18 ∗ H37 ∗ H16 ∗ H35 ∗ H39 ∗ H22 ∗
  H20 ∗ H33 ∗ H31 ∗ H7 ∗ H34 ∗ H38 ∗ H21 ∗ H12 ∗ H40 ∗ H15 ∗
  H17 ∗ H2 ∗ H23 ∗ H29 ∗ H28 ∗ H4 ∗ H25 ∗ H13 ∗ H19 ∗ H8
  ⊢
  H7 ∗ H23 ∗ H19 ∗ H2 ∗ H25 ∗ H16 ∗ H13 ∗ H5 ∗ H8 ∗ H37 ∗
  H6 ∗ H12 ∗ H26 ∗ H34 ∗ H9 ∗ H40 ∗ H18 ∗ H36 ∗ H11 ∗ H32 ∗
  H35 ∗ H24 ∗ H22 ∗ H14 ∗ H3 ∗ H30 ∗ H33 ∗ H21 ∗ H31 ∗ H4 ∗
  H28 ∗ H10 ∗ H15 ∗ H20 ∗ H17 ∗ H38 ∗ H39 ∗ H1 ∗ H27 ∗ H29 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 : PROP) :
  H10 ∗ H6 ∗ H1 ∗ H14 ∗ H9 ∗ H30 ∗ H36 ∗ H24 ∗ H32 ∗ H26 ∗
  H5 ∗ H27 ∗ H3 ∗ H11 ∗ H18 ∗ H37 ∗ H16 ∗ H35 ∗ H39 ∗ H22 ∗
  H20 ∗ H33 ∗ H31 ∗ H7 ∗ H34 ∗ H38 ∗ H21 ∗ H12 ∗ H40 ∗ H15 ∗
  H17 ∗ H2 ∗ H23 ∗ H29 ∗ H28 ∗ H4 ∗ H25 ∗ H13 ∗ H19 ∗ H8
  ⊢
  H7 ∗ H23 ∗ H19 ∗ H2 ∗ H25 ∗ H16 ∗ H13 ∗ H5 ∗ H8 ∗ H37 ∗
  H6 ∗ H12 ∗ H26 ∗ H34 ∗ H9 ∗ H40 ∗ H18 ∗ H36 ∗ H11 ∗ H32 ∗
  H35 ∗ H24 ∗ H22 ∗ H14 ∗ H3 ∗ H30 ∗ H33 ∗ H21 ∗ H31 ∗ H4 ∗
  H28 ∗ H10 ∗ H15 ∗ H20 ∗ H17 ∗ H38 ∗ H39 ∗ H1 ∗ H27 ∗ H29 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_RAW2
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw2
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 : PROP) :
  H10 ∗ H6 ∗ H1 ∗ H14 ∗ H9 ∗ H30 ∗ H36 ∗ H24 ∗ H32 ∗ H26 ∗
  H5 ∗ H27 ∗ H3 ∗ H11 ∗ H18 ∗ H37 ∗ H16 ∗ H35 ∗ H39 ∗ H22 ∗
  H20 ∗ H33 ∗ H31 ∗ H7 ∗ H34 ∗ H38 ∗ H21 ∗ H12 ∗ H40 ∗ H15 ∗
  H17 ∗ H2 ∗ H23 ∗ H29 ∗ H28 ∗ H4 ∗ H25 ∗ H13 ∗ H19 ∗ H8
  ⊢
  H7 ∗ H23 ∗ H19 ∗ H2 ∗ H25 ∗ H16 ∗ H13 ∗ H5 ∗ H8 ∗ H37 ∗
  H6 ∗ H12 ∗ H26 ∗ H34 ∗ H9 ∗ H40 ∗ H18 ∗ H36 ∗ H11 ∗ H32 ∗
  H35 ∗ H24 ∗ H22 ∗ H14 ∗ H3 ∗ H30 ∗ H33 ∗ H21 ∗ H31 ∗ H4 ∗
  H28 ∗ H10 ∗ H15 ∗ H20 ∗ H17 ∗ H38 ∗ H39 ∗ H1 ∗ H27 ∗ H29 := by
  timed "tactic_us" => yolo_raw2
end B_RAW2

#print axioms B_PR.q
#raw_bench B_PR.q 5
#print axioms B_RAW.q
#raw_bench B_RAW.q 5
#print axioms B_RAW2.q
#raw_bench B_RAW2.q 5
