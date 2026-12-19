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
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 10 ∗
  P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗ P 20 ∗
  P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗ P 30 ∗
  P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗ P 40 ∗
  P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗ P 50 ∗
  P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗ P 60 ∗
  P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗ P 70 ∗
  P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗ P 80 ∗
  P 81 ∗ P 82 ∗ P 83 ∗ P 84 ∗ P 85 ∗ P 86 ∗ P 87 ∗ P 88 ∗ P 89 ∗ P 90 ∗
  P 91 ∗ P 92 ∗ P 93 ∗ P 94 ∗ P 95 ∗ P 96 ∗ P 97 ∗ P 98 ∗ P 99 ∗ P 100 ∗
  P 101 ∗ P 102 ∗ P 103 ∗ P 104 ∗ P 105 ∗ P 106 ∗ P 107 ∗ P 108 ∗ P 109 ∗ P 110 ∗
  P 111 ∗ P 112 ∗ P 113 ∗ P 114 ∗ P 115 ∗ P 116 ∗ P 117 ∗ P 118 ∗ P 119 ∗ P 120 ∗
  P 121 ∗ P 122 ∗ P 123 ∗ P 124 ∗ P 125 ∗ P 126 ∗ P 127 ∗ P 128 ∗ P 129 ∗ P 130 ∗
  P 131 ∗ P 132 ∗ P 133 ∗ P 134 ∗ P 135 ∗ P 136 ∗ P 137 ∗ P 138 ∗ P 139 ∗ P 140 ∗
  P 141 ∗ P 142 ∗ P 143 ∗ P 144 ∗ P 145 ∗ P 146 ∗ P 147 ∗ P 148 ∗ P 149 ∗ P 150 ∗
  P 151 ∗ P 152 ∗ P 153 ∗ P 154 ∗ P 155 ∗ P 156 ∗ P 157 ∗ P 158 ∗ P 159 ∗ P 0 := by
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
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 10 ∗
  P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗ P 20 ∗
  P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗ P 30 ∗
  P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗ P 40 ∗
  P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗ P 50 ∗
  P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗ P 60 ∗
  P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗ P 70 ∗
  P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗ P 80 ∗
  P 81 ∗ P 82 ∗ P 83 ∗ P 84 ∗ P 85 ∗ P 86 ∗ P 87 ∗ P 88 ∗ P 89 ∗ P 90 ∗
  P 91 ∗ P 92 ∗ P 93 ∗ P 94 ∗ P 95 ∗ P 96 ∗ P 97 ∗ P 98 ∗ P 99 ∗ P 100 ∗
  P 101 ∗ P 102 ∗ P 103 ∗ P 104 ∗ P 105 ∗ P 106 ∗ P 107 ∗ P 108 ∗ P 109 ∗ P 110 ∗
  P 111 ∗ P 112 ∗ P 113 ∗ P 114 ∗ P 115 ∗ P 116 ∗ P 117 ∗ P 118 ∗ P 119 ∗ P 120 ∗
  P 121 ∗ P 122 ∗ P 123 ∗ P 124 ∗ P 125 ∗ P 126 ∗ P 127 ∗ P 128 ∗ P 129 ∗ P 130 ∗
  P 131 ∗ P 132 ∗ P 133 ∗ P 134 ∗ P 135 ∗ P 136 ∗ P 137 ∗ P 138 ∗ P 139 ∗ P 140 ∗
  P 141 ∗ P 142 ∗ P 143 ∗ P 144 ∗ P 145 ∗ P 146 ∗ P 147 ∗ P 148 ∗ P 149 ∗ P 150 ∗
  P 151 ∗ P 152 ∗ P 153 ∗ P 154 ∗ P 155 ∗ P 156 ∗ P 157 ∗ P 158 ∗ P 159 ∗ P 0 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw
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
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 10 ∗
  P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗ P 20 ∗
  P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗ P 30 ∗
  P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗ P 40 ∗
  P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗ P 50 ∗
  P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗ P 60 ∗
  P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗ P 70 ∗
  P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗ P 80 ∗
  P 81 ∗ P 82 ∗ P 83 ∗ P 84 ∗ P 85 ∗ P 86 ∗ P 87 ∗ P 88 ∗ P 89 ∗ P 90 ∗
  P 91 ∗ P 92 ∗ P 93 ∗ P 94 ∗ P 95 ∗ P 96 ∗ P 97 ∗ P 98 ∗ P 99 ∗ P 100 ∗
  P 101 ∗ P 102 ∗ P 103 ∗ P 104 ∗ P 105 ∗ P 106 ∗ P 107 ∗ P 108 ∗ P 109 ∗ P 110 ∗
  P 111 ∗ P 112 ∗ P 113 ∗ P 114 ∗ P 115 ∗ P 116 ∗ P 117 ∗ P 118 ∗ P 119 ∗ P 120 ∗
  P 121 ∗ P 122 ∗ P 123 ∗ P 124 ∗ P 125 ∗ P 126 ∗ P 127 ∗ P 128 ∗ P 129 ∗ P 130 ∗
  P 131 ∗ P 132 ∗ P 133 ∗ P 134 ∗ P 135 ∗ P 136 ∗ P 137 ∗ P 138 ∗ P 139 ∗ P 140 ∗
  P 141 ∗ P 142 ∗ P 143 ∗ P 144 ∗ P 145 ∗ P 146 ∗ P 147 ∗ P 148 ∗ P 149 ∗ P 150 ∗
  P 151 ∗ P 152 ∗ P 153 ∗ P 154 ∗ P 155 ∗ P 156 ∗ P 157 ∗ P 158 ∗ P 159 ∗ P 0 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_RAW2
theorem w {PROP : Type u} [bi : Iris.BI PROP] [aff : BIAffine PROP] (A B : PROP) : A ∗ B ⊢ B ∗ A := by
  timed "tactic_us" => yolo_raw2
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
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 10 ∗
  P 11 ∗ P 12 ∗ P 13 ∗ P 14 ∗ P 15 ∗ P 16 ∗ P 17 ∗ P 18 ∗ P 19 ∗ P 20 ∗
  P 21 ∗ P 22 ∗ P 23 ∗ P 24 ∗ P 25 ∗ P 26 ∗ P 27 ∗ P 28 ∗ P 29 ∗ P 30 ∗
  P 31 ∗ P 32 ∗ P 33 ∗ P 34 ∗ P 35 ∗ P 36 ∗ P 37 ∗ P 38 ∗ P 39 ∗ P 40 ∗
  P 41 ∗ P 42 ∗ P 43 ∗ P 44 ∗ P 45 ∗ P 46 ∗ P 47 ∗ P 48 ∗ P 49 ∗ P 50 ∗
  P 51 ∗ P 52 ∗ P 53 ∗ P 54 ∗ P 55 ∗ P 56 ∗ P 57 ∗ P 58 ∗ P 59 ∗ P 60 ∗
  P 61 ∗ P 62 ∗ P 63 ∗ P 64 ∗ P 65 ∗ P 66 ∗ P 67 ∗ P 68 ∗ P 69 ∗ P 70 ∗
  P 71 ∗ P 72 ∗ P 73 ∗ P 74 ∗ P 75 ∗ P 76 ∗ P 77 ∗ P 78 ∗ P 79 ∗ P 80 ∗
  P 81 ∗ P 82 ∗ P 83 ∗ P 84 ∗ P 85 ∗ P 86 ∗ P 87 ∗ P 88 ∗ P 89 ∗ P 90 ∗
  P 91 ∗ P 92 ∗ P 93 ∗ P 94 ∗ P 95 ∗ P 96 ∗ P 97 ∗ P 98 ∗ P 99 ∗ P 100 ∗
  P 101 ∗ P 102 ∗ P 103 ∗ P 104 ∗ P 105 ∗ P 106 ∗ P 107 ∗ P 108 ∗ P 109 ∗ P 110 ∗
  P 111 ∗ P 112 ∗ P 113 ∗ P 114 ∗ P 115 ∗ P 116 ∗ P 117 ∗ P 118 ∗ P 119 ∗ P 120 ∗
  P 121 ∗ P 122 ∗ P 123 ∗ P 124 ∗ P 125 ∗ P 126 ∗ P 127 ∗ P 128 ∗ P 129 ∗ P 130 ∗
  P 131 ∗ P 132 ∗ P 133 ∗ P 134 ∗ P 135 ∗ P 136 ∗ P 137 ∗ P 138 ∗ P 139 ∗ P 140 ∗
  P 141 ∗ P 142 ∗ P 143 ∗ P 144 ∗ P 145 ∗ P 146 ∗ P 147 ∗ P 148 ∗ P 149 ∗ P 150 ∗
  P 151 ∗ P 152 ∗ P 153 ∗ P 154 ∗ P 155 ∗ P 156 ∗ P 157 ∗ P 158 ∗ P 159 ∗ P 0 := by
  timed "tactic_us" => yolo_raw2
end B_RAW2

#print axioms B_PR.q
#raw_bench B_PR.q 3
#print axioms B_RAW.q
#raw_bench B_RAW.q 3
#print axioms B_RAW2.q
#raw_bench B_RAW2.q 3
