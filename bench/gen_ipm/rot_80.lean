import SPLean.Bench.Aligned
open Iris.BI hiding sep Embed
open YoloBench
universe u
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace B_IPM
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => (iintro ⟨HA, HB⟩; iframe)
theorem q {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (P : Nat → PROP) :
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗
  P 10 ∗ P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗
  P 20 ∗ P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗
  P 30 ∗ P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗
  P 40 ∗ P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗
  P 50 ∗ P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗
  P 60 ∗ P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗
  P 70 ∗ P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79
  ⊢
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 10 ∗
  P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗ P 20 ∗
  P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗ P 30 ∗
  P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗ P 40 ∗
  P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗ P 50 ∗
  P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗ P 60 ∗
  P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗ P 70 ∗
  P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗ P 0 := by
  timed "tactic_us" => (iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21, H22, H23, H24, H25, H26, H27, H28, H29, H30, H31, H32, H33, H34, H35, H36, H37, H38, H39, H40, H41, H42, H43, H44, H45, H46, H47, H48, H49, H50, H51, H52, H53, H54, H55, H56, H57, H58, H59, H60, H61, H62, H63, H64, H65, H66, H67, H68, H69, H70, H71, H72, H73, H74, H75, H76, H77, H78, H79⟩; iframe)
end B_IPM

#print axioms B_IPM.q
#raw_bench B_IPM.q 3
