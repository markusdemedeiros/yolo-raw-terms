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
  P 70 ∗ P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗
  P 80 ∗ P 81 ∗ P 82 ∗ P 83 ∗ P 84 ∗ P 85 ∗ P 86 ∗ P 87 ∗ P 88 ∗ P 89 ∗
  P 90 ∗ P 91 ∗ P 92 ∗ P 93 ∗ P 94 ∗ P 95 ∗ P 96 ∗ P 97 ∗ P 98 ∗ P 99 ∗
  P 100 ∗ P 101 ∗ P 102 ∗ P 103 ∗ P 104 ∗ P 105 ∗ P 106 ∗ P 107 ∗ P 108 ∗ P 109 ∗
  P 110 ∗ P 111 ∗ P 112 ∗ P 113 ∗ P 114 ∗ P 115 ∗ P 116 ∗ P 117 ∗ P 118 ∗ P 119 ∗
  P 120 ∗ P 121 ∗ P 122 ∗ P 123 ∗ P 124 ∗ P 125 ∗ P 126 ∗ P 127 ∗ P 128 ∗ P 129 ∗
  P 130 ∗ P 131 ∗ P 132 ∗ P 133 ∗ P 134 ∗ P 135 ∗ P 136 ∗ P 137 ∗ P 138 ∗ P 139 ∗
  P 140 ∗ P 141 ∗ P 142 ∗ P 143 ∗ P 144 ∗ P 145 ∗ P 146 ∗ P 147 ∗ P 148 ∗ P 149 ∗
  P 150 ∗ P 151 ∗ P 152 ∗ P 153 ∗ P 154 ∗ P 155 ∗ P 156 ∗ P 157 ∗ P 158 ∗ P 159
  ⊢
  P 159 ∗ P 158 ∗ P 157 ∗ P 156 ∗ P 155 ∗ P 154 ∗ P 153 ∗ P 152 ∗ P 151 ∗ P 150 ∗
  P 149 ∗ P 148 ∗ P 147 ∗ P 146 ∗ P 145 ∗ P 144 ∗ P 143 ∗ P 142 ∗ P 141 ∗ P 140 ∗
  P 139 ∗ P 138 ∗ P 137 ∗ P 136 ∗ P 135 ∗ P 134 ∗ P 133 ∗ P 132 ∗ P 131 ∗ P 130 ∗
  P 129 ∗ P 128 ∗ P 127 ∗ P 126 ∗ P 125 ∗ P 124 ∗ P 123 ∗ P 122 ∗ P 121 ∗ P 120 ∗
  P 119 ∗ P 118 ∗ P 117 ∗ P 116 ∗ P 115 ∗ P 114 ∗ P 113 ∗ P 112 ∗ P 111 ∗ P 110 ∗
  P 109 ∗ P 108 ∗ P 107 ∗ P 106 ∗ P 105 ∗ P 104 ∗ P 103 ∗ P 102 ∗ P 101 ∗ P 100 ∗
  P 99 ∗ P 98 ∗ P 97 ∗ P 96 ∗ P 95 ∗ P 94 ∗ P 93 ∗ P 92 ∗ P 91 ∗ P 90 ∗
  P 89 ∗ P 88 ∗ P 87 ∗ P 86 ∗ P 85 ∗ P 84 ∗ P 83 ∗ P 82 ∗ P 81 ∗ P 80 ∗
  P 79 ∗ P 78 ∗ P 77 ∗ P 76 ∗ P 75 ∗ P 74 ∗ P 73 ∗ P 72 ∗ P 71 ∗ P 70 ∗
  P 69 ∗ P 68 ∗ P 67 ∗ P 66 ∗ P 65 ∗ P 64 ∗ P 63 ∗ P 62 ∗ P 61 ∗ P 60 ∗
  P 59 ∗ P 58 ∗ P 57 ∗ P 56 ∗ P 55 ∗ P 54 ∗ P 53 ∗ P 52 ∗ P 51 ∗ P 50 ∗
  P 49 ∗ P 48 ∗ P 47 ∗ P 46 ∗ P 45 ∗ P 44 ∗ P 43 ∗ P 42 ∗ P 41 ∗ P 40 ∗
  P 39 ∗ P 38 ∗ P 37 ∗ P 36 ∗ P 35 ∗ P 34 ∗ P 33 ∗ P 32 ∗ P 31 ∗ P 30 ∗
  P 29 ∗ P 28 ∗ P 27 ∗ P 26 ∗ P 25 ∗ P 24 ∗ P 23 ∗ P 22 ∗ P 21 ∗ P 20 ∗
  P 19 ∗ P 18 ∗ P 17 ∗ P 16 ∗ P 15 ∗ P 14 ∗ P 13 ∗ P 12 ∗ P 11 ∗ P 10 ∗
  P 9 ∗ P 8 ∗ P 7 ∗ P 6 ∗ P 5 ∗ P 4 ∗ P 3 ∗ P 2 ∗ P 1 ∗ P 0 := by
  timed "tactic_us" => (iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21, H22, H23, H24, H25, H26, H27, H28, H29, H30, H31, H32, H33, H34, H35, H36, H37, H38, H39, H40, H41, H42, H43, H44, H45, H46, H47, H48, H49, H50, H51, H52, H53, H54, H55, H56, H57, H58, H59, H60, H61, H62, H63, H64, H65, H66, H67, H68, H69, H70, H71, H72, H73, H74, H75, H76, H77, H78, H79, H80, H81, H82, H83, H84, H85, H86, H87, H88, H89, H90, H91, H92, H93, H94, H95, H96, H97, H98, H99, H100, H101, H102, H103, H104, H105, H106, H107, H108, H109, H110, H111, H112, H113, H114, H115, H116, H117, H118, H119, H120, H121, H122, H123, H124, H125, H126, H127, H128, H129, H130, H131, H132, H133, H134, H135, H136, H137, H138, H139, H140, H141, H142, H143, H144, H145, H146, H147, H148, H149, H150, H151, H152, H153, H154, H155, H156, H157, H158, H159⟩; iframe)
end B_IPM

#print axioms B_IPM.q
#raw_bench B_IPM.q 3
