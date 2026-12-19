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
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 : PROP) :
  H69 ∗ H60 ∗ H2 ∗ H36 ∗ H47 ∗ H76 ∗ H25 ∗ H28 ∗ H38 ∗ H24 ∗
  H62 ∗ H31 ∗ H41 ∗ H80 ∗ H50 ∗ H20 ∗ H8 ∗ H78 ∗ H15 ∗ H3 ∗
  H68 ∗ H70 ∗ H51 ∗ H57 ∗ H52 ∗ H55 ∗ H65 ∗ H34 ∗ H42 ∗ H58 ∗
  H39 ∗ H44 ∗ H26 ∗ H6 ∗ H45 ∗ H40 ∗ H17 ∗ H5 ∗ H63 ∗ H32 ∗
  H11 ∗ H53 ∗ H73 ∗ H12 ∗ H18 ∗ H23 ∗ H10 ∗ H14 ∗ H22 ∗ H1 ∗
  H13 ∗ H48 ∗ H66 ∗ H46 ∗ H30 ∗ H64 ∗ H54 ∗ H21 ∗ H79 ∗ H74 ∗
  H71 ∗ H37 ∗ H33 ∗ H59 ∗ H56 ∗ H29 ∗ H61 ∗ H7 ∗ H9 ∗ H19 ∗
  H35 ∗ H16 ∗ H77 ∗ H67 ∗ H4 ∗ H43 ∗ H27 ∗ H72 ∗ H75 ∗ H49
  ⊢
  H74 ∗ H59 ∗ H7 ∗ H32 ∗ H45 ∗ H20 ∗ H62 ∗ H46 ∗ H37 ∗ H12 ∗
  H47 ∗ H15 ∗ H56 ∗ H79 ∗ H64 ∗ H67 ∗ H78 ∗ H14 ∗ H65 ∗ H21 ∗
  H76 ∗ H18 ∗ H22 ∗ H38 ∗ H5 ∗ H19 ∗ H24 ∗ H6 ∗ H29 ∗ H43 ∗
  H4 ∗ H2 ∗ H58 ∗ H48 ∗ H80 ∗ H61 ∗ H40 ∗ H66 ∗ H13 ∗ H41 ∗
  H72 ∗ H1 ∗ H34 ∗ H57 ∗ H36 ∗ H33 ∗ H68 ∗ H27 ∗ H69 ∗ H75 ∗
  H63 ∗ H26 ∗ H50 ∗ H30 ∗ H10 ∗ H8 ∗ H42 ∗ H11 ∗ H51 ∗ H23 ∗
  H39 ∗ H60 ∗ H28 ∗ H53 ∗ H25 ∗ H44 ∗ H16 ∗ H3 ∗ H49 ∗ H31 ∗
  H9 ∗ H35 ∗ H77 ∗ H71 ∗ H55 ∗ H70 ∗ H52 ∗ H73 ∗ H54 ∗ H17 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => xsimp'
set_option hsimp.yolo false in
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 : PROP) :
  H69 ∗ H60 ∗ H2 ∗ H36 ∗ H47 ∗ H76 ∗ H25 ∗ H28 ∗ H38 ∗ H24 ∗
  H62 ∗ H31 ∗ H41 ∗ H80 ∗ H50 ∗ H20 ∗ H8 ∗ H78 ∗ H15 ∗ H3 ∗
  H68 ∗ H70 ∗ H51 ∗ H57 ∗ H52 ∗ H55 ∗ H65 ∗ H34 ∗ H42 ∗ H58 ∗
  H39 ∗ H44 ∗ H26 ∗ H6 ∗ H45 ∗ H40 ∗ H17 ∗ H5 ∗ H63 ∗ H32 ∗
  H11 ∗ H53 ∗ H73 ∗ H12 ∗ H18 ∗ H23 ∗ H10 ∗ H14 ∗ H22 ∗ H1 ∗
  H13 ∗ H48 ∗ H66 ∗ H46 ∗ H30 ∗ H64 ∗ H54 ∗ H21 ∗ H79 ∗ H74 ∗
  H71 ∗ H37 ∗ H33 ∗ H59 ∗ H56 ∗ H29 ∗ H61 ∗ H7 ∗ H9 ∗ H19 ∗
  H35 ∗ H16 ∗ H77 ∗ H67 ∗ H4 ∗ H43 ∗ H27 ∗ H72 ∗ H75 ∗ H49
  ⊢
  H74 ∗ H59 ∗ H7 ∗ H32 ∗ H45 ∗ H20 ∗ H62 ∗ H46 ∗ H37 ∗ H12 ∗
  H47 ∗ H15 ∗ H56 ∗ H79 ∗ H64 ∗ H67 ∗ H78 ∗ H14 ∗ H65 ∗ H21 ∗
  H76 ∗ H18 ∗ H22 ∗ H38 ∗ H5 ∗ H19 ∗ H24 ∗ H6 ∗ H29 ∗ H43 ∗
  H4 ∗ H2 ∗ H58 ∗ H48 ∗ H80 ∗ H61 ∗ H40 ∗ H66 ∗ H13 ∗ H41 ∗
  H72 ∗ H1 ∗ H34 ∗ H57 ∗ H36 ∗ H33 ∗ H68 ∗ H27 ∗ H69 ∗ H75 ∗
  H63 ∗ H26 ∗ H50 ∗ H30 ∗ H10 ∗ H8 ∗ H42 ∗ H11 ∗ H51 ∗ H23 ∗
  H39 ∗ H60 ∗ H28 ∗ H53 ∗ H25 ∗ H44 ∗ H16 ∗ H3 ∗ H49 ∗ H31 ∗
  H9 ∗ H35 ∗ H77 ∗ H71 ∗ H55 ∗ H70 ∗ H52 ∗ H73 ∗ H54 ∗ H17 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 : PROP) :
  H69 ∗ H60 ∗ H2 ∗ H36 ∗ H47 ∗ H76 ∗ H25 ∗ H28 ∗ H38 ∗ H24 ∗
  H62 ∗ H31 ∗ H41 ∗ H80 ∗ H50 ∗ H20 ∗ H8 ∗ H78 ∗ H15 ∗ H3 ∗
  H68 ∗ H70 ∗ H51 ∗ H57 ∗ H52 ∗ H55 ∗ H65 ∗ H34 ∗ H42 ∗ H58 ∗
  H39 ∗ H44 ∗ H26 ∗ H6 ∗ H45 ∗ H40 ∗ H17 ∗ H5 ∗ H63 ∗ H32 ∗
  H11 ∗ H53 ∗ H73 ∗ H12 ∗ H18 ∗ H23 ∗ H10 ∗ H14 ∗ H22 ∗ H1 ∗
  H13 ∗ H48 ∗ H66 ∗ H46 ∗ H30 ∗ H64 ∗ H54 ∗ H21 ∗ H79 ∗ H74 ∗
  H71 ∗ H37 ∗ H33 ∗ H59 ∗ H56 ∗ H29 ∗ H61 ∗ H7 ∗ H9 ∗ H19 ∗
  H35 ∗ H16 ∗ H77 ∗ H67 ∗ H4 ∗ H43 ∗ H27 ∗ H72 ∗ H75 ∗ H49
  ⊢
  H74 ∗ H59 ∗ H7 ∗ H32 ∗ H45 ∗ H20 ∗ H62 ∗ H46 ∗ H37 ∗ H12 ∗
  H47 ∗ H15 ∗ H56 ∗ H79 ∗ H64 ∗ H67 ∗ H78 ∗ H14 ∗ H65 ∗ H21 ∗
  H76 ∗ H18 ∗ H22 ∗ H38 ∗ H5 ∗ H19 ∗ H24 ∗ H6 ∗ H29 ∗ H43 ∗
  H4 ∗ H2 ∗ H58 ∗ H48 ∗ H80 ∗ H61 ∗ H40 ∗ H66 ∗ H13 ∗ H41 ∗
  H72 ∗ H1 ∗ H34 ∗ H57 ∗ H36 ∗ H33 ∗ H68 ∗ H27 ∗ H69 ∗ H75 ∗
  H63 ∗ H26 ∗ H50 ∗ H30 ∗ H10 ∗ H8 ∗ H42 ∗ H11 ∗ H51 ∗ H23 ∗
  H39 ∗ H60 ∗ H28 ∗ H53 ∗ H25 ∗ H44 ∗ H16 ∗ H3 ∗ H49 ∗ H31 ∗
  H9 ∗ H35 ∗ H77 ∗ H71 ∗ H55 ∗ H70 ∗ H52 ∗ H73 ∗ H54 ∗ H17 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_RAW2
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw2
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33 H34 H35 H36 H37 H38 H39 H40 H41 H42 H43 H44 H45 H46 H47 H48 H49 H50 H51 H52 H53 H54 H55 H56 H57 H58 H59 H60 H61 H62 H63 H64 H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 : PROP) :
  H69 ∗ H60 ∗ H2 ∗ H36 ∗ H47 ∗ H76 ∗ H25 ∗ H28 ∗ H38 ∗ H24 ∗
  H62 ∗ H31 ∗ H41 ∗ H80 ∗ H50 ∗ H20 ∗ H8 ∗ H78 ∗ H15 ∗ H3 ∗
  H68 ∗ H70 ∗ H51 ∗ H57 ∗ H52 ∗ H55 ∗ H65 ∗ H34 ∗ H42 ∗ H58 ∗
  H39 ∗ H44 ∗ H26 ∗ H6 ∗ H45 ∗ H40 ∗ H17 ∗ H5 ∗ H63 ∗ H32 ∗
  H11 ∗ H53 ∗ H73 ∗ H12 ∗ H18 ∗ H23 ∗ H10 ∗ H14 ∗ H22 ∗ H1 ∗
  H13 ∗ H48 ∗ H66 ∗ H46 ∗ H30 ∗ H64 ∗ H54 ∗ H21 ∗ H79 ∗ H74 ∗
  H71 ∗ H37 ∗ H33 ∗ H59 ∗ H56 ∗ H29 ∗ H61 ∗ H7 ∗ H9 ∗ H19 ∗
  H35 ∗ H16 ∗ H77 ∗ H67 ∗ H4 ∗ H43 ∗ H27 ∗ H72 ∗ H75 ∗ H49
  ⊢
  H74 ∗ H59 ∗ H7 ∗ H32 ∗ H45 ∗ H20 ∗ H62 ∗ H46 ∗ H37 ∗ H12 ∗
  H47 ∗ H15 ∗ H56 ∗ H79 ∗ H64 ∗ H67 ∗ H78 ∗ H14 ∗ H65 ∗ H21 ∗
  H76 ∗ H18 ∗ H22 ∗ H38 ∗ H5 ∗ H19 ∗ H24 ∗ H6 ∗ H29 ∗ H43 ∗
  H4 ∗ H2 ∗ H58 ∗ H48 ∗ H80 ∗ H61 ∗ H40 ∗ H66 ∗ H13 ∗ H41 ∗
  H72 ∗ H1 ∗ H34 ∗ H57 ∗ H36 ∗ H33 ∗ H68 ∗ H27 ∗ H69 ∗ H75 ∗
  H63 ∗ H26 ∗ H50 ∗ H30 ∗ H10 ∗ H8 ∗ H42 ∗ H11 ∗ H51 ∗ H23 ∗
  H39 ∗ H60 ∗ H28 ∗ H53 ∗ H25 ∗ H44 ∗ H16 ∗ H3 ∗ H49 ∗ H31 ∗
  H9 ∗ H35 ∗ H77 ∗ H71 ∗ H55 ∗ H70 ∗ H52 ∗ H73 ∗ H54 ∗ H17 := by
  timed "tactic_us" => yolo_raw2
end B_RAW2

#print axioms B_PR.q
#raw_bench B_PR.q 5
#print axioms B_RAW.q
#raw_bench B_RAW.q 5
#print axioms B_RAW2.q
#raw_bench B_RAW2.q 5
