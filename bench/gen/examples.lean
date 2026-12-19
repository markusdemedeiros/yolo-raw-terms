import SPLean.Bench.Aligned
open Iris.BI hiding sep Embed
open YoloBench
universe u
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {PROP : Type u} [Iris.BI PROP] [BIAffine PROP]

namespace B_YO
set_option hsimp.yolo true in
theorem refl (H : PROP) : H ⊢ H := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem refl (H : PROP) : H ⊢ H := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem refl (H : PROP) : H ⊢ H := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem keep_left (H1 H2 : PROP) : H1 ∗ H2 ⊢ H1 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem keep_left (H1 H2 : PROP) : H1 ∗ H2 ⊢ H1 := by
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_PR

namespace B_RAW
theorem keep_left (H1 H2 : PROP) : H1 ∗ H2 ⊢ H1 := by
  timed "tactic_us" => yolo_raw
  iintro _
  iempintro
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem keep_right (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem keep_right (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 := by
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_PR

namespace B_RAW
theorem keep_right (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 := by
  timed "tactic_us" => yolo_raw
  iintro _
  iempintro
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem swap_pair (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 ∗ H1 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem swap_pair (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 ∗ H1 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem swap_pair (H1 H2 : PROP) : H1 ∗ H2 ⊢ H2 ∗ H1 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem rotate_triple (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 ∗ H3 ∗ H1 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem rotate_triple (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 ∗ H3 ∗ H1 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem rotate_triple (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 ∗ H3 ∗ H1 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem select_middle (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem select_middle (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 := by
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_PR

namespace B_RAW
theorem select_middle (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H2 := by
  timed "tactic_us" => yolo_raw
  iintro _
  iempintro
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem select_ends (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H3 ∗ H1 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem select_ends (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H3 ∗ H1 := by
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_PR

namespace B_RAW
theorem select_ends (H1 H2 H3 : PROP) : H1 ∗ H2 ∗ H3 ⊢ H3 ∗ H1 := by
  timed "tactic_us" => yolo_raw
  iintro _
  iempintro
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem apply_wand (H1 H2 : PROP) : (H1 -∗ H2) ∗ H1 ⊢ H2 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem apply_wand (H1 H2 : PROP) : (H1 -∗ H2) ∗ H1 ⊢ H2 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem apply_wand (H1 H2 : PROP) : (H1 -∗ H2) ∗ H1 ⊢ H2 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem apply_wand_with_frame (H1 H2 H3 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ⊢ H3 ∗ H2 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem apply_wand_with_frame (H1 H2 H3 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ⊢ H3 ∗ H2 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem apply_wand_with_frame (H1 H2 H3 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ⊢ H3 ∗ H2 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem apply_wand_keep_frame (H1 H2 H3 H4 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ⊢ H3 ∗ H2 ∗ H4 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem apply_wand_keep_frame (H1 H2 H3 H4 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ⊢ H3 ∗ H2 ∗ H4 := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem apply_wand_keep_frame (H1 H2 H3 H4 : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ⊢ H3 ∗ H2 ∗ H4 := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem emp_left (H : PROP) : emp ∗ H ⊢ H := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem emp_left (H : PROP) : emp ∗ H ⊢ H := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem emp_left (H : PROP) : emp ∗ H ⊢ H := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem emp_right (H : PROP) : H ∗ emp ⊢ H := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem emp_right (H : PROP) : H ∗ emp ⊢ H := by
  timed "tactic_us" => xsimp'
end B_PR

namespace B_RAW
theorem emp_right (H : PROP) : H ∗ emp ⊢ H := by
  timed "tactic_us" => yolo_raw
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem true_frame (H : PROP) : H ∗ True ⊢ H := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem true_frame (H : PROP) : H ∗ True ⊢ H := by
  timed "tactic_us" => xsimp'
  iintro _
  iempintro
end B_PR

namespace B_RAW
theorem true_frame (H : PROP) : H ∗ True ⊢ H := by
  timed "tactic_us" => yolo_raw
  iintro _
  iempintro
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem later_step (P : PROP) : □ ▷^[5] P ∗ ▷^[3] P ⊢ ▷^[4] P := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP1
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem later_step (P : PROP) : □ ▷^[5] P ∗ ▷^[3] P ⊢ ▷^[4] P := by
  timed "tactic_us" => xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP1
end B_PR

namespace B_RAW
theorem later_step (P : PROP) : □ ▷^[5] P ∗ ▷^[3] P ⊢ ▷^[4] P := by
  timed "tactic_us" => yolo_raw
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP1
end B_RAW

namespace B_YO
set_option hsimp.yolo true in
theorem ipm_mix (P : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ∗ □ ▷^[5] P ∗ ▷^[3] P ⊢ H3 ∗ H2 ∗ ▷^[4] P ∗ H4 := by
  test_mode_init_current_position
  timed "tactic_us" => xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP2
end B_YO

#copy_scripts B_YO B_PR
namespace B_PR
set_option hsimp.yolo false in
theorem ipm_mix (P : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ∗ □ ▷^[5] P ∗ ▷^[3] P ⊢ H3 ∗ H2 ∗ ▷^[4] P ∗ H4 := by
  timed "tactic_us" => xsimp'
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP2
end B_PR

namespace B_RAW
theorem ipm_mix (P : PROP) : (H1 -∗ H2) ∗ H1 ∗ H3 ∗ H4 ∗ □ ▷^[5] P ∗ ▷^[3] P ⊢ H3 ∗ H2 ∗ ▷^[4] P ∗ H4 := by
  timed "tactic_us" => yolo_raw
  iintro ⟨HP1, HP2⟩
  imodintro
  iexact HP2
end B_RAW

#print axioms B_PR.refl
#raw_bench B_PR.refl 9
#print axioms B_RAW.refl
#raw_bench B_RAW.refl 9
#print axioms B_PR.keep_left
#raw_bench B_PR.keep_left 9
#print axioms B_RAW.keep_left
#raw_bench B_RAW.keep_left 9
#print axioms B_PR.keep_right
#raw_bench B_PR.keep_right 9
#print axioms B_RAW.keep_right
#raw_bench B_RAW.keep_right 9
#print axioms B_PR.swap_pair
#raw_bench B_PR.swap_pair 9
#print axioms B_RAW.swap_pair
#raw_bench B_RAW.swap_pair 9
#print axioms B_PR.rotate_triple
#raw_bench B_PR.rotate_triple 9
#print axioms B_RAW.rotate_triple
#raw_bench B_RAW.rotate_triple 9
#print axioms B_PR.select_middle
#raw_bench B_PR.select_middle 9
#print axioms B_RAW.select_middle
#raw_bench B_RAW.select_middle 9
#print axioms B_PR.select_ends
#raw_bench B_PR.select_ends 9
#print axioms B_RAW.select_ends
#raw_bench B_RAW.select_ends 9
#print axioms B_PR.apply_wand
#raw_bench B_PR.apply_wand 9
#print axioms B_RAW.apply_wand
#raw_bench B_RAW.apply_wand 9
#print axioms B_PR.apply_wand_with_frame
#raw_bench B_PR.apply_wand_with_frame 9
#print axioms B_RAW.apply_wand_with_frame
#raw_bench B_RAW.apply_wand_with_frame 9
#print axioms B_PR.apply_wand_keep_frame
#raw_bench B_PR.apply_wand_keep_frame 9
#print axioms B_RAW.apply_wand_keep_frame
#raw_bench B_RAW.apply_wand_keep_frame 9
#print axioms B_PR.emp_left
#raw_bench B_PR.emp_left 9
#print axioms B_RAW.emp_left
#raw_bench B_RAW.emp_left 9
#print axioms B_PR.emp_right
#raw_bench B_PR.emp_right 9
#print axioms B_RAW.emp_right
#raw_bench B_RAW.emp_right 9
#print axioms B_PR.true_frame
#raw_bench B_PR.true_frame 9
#print axioms B_RAW.true_frame
#raw_bench B_RAW.true_frame 9
#print axioms B_PR.later_step
#raw_bench B_PR.later_step 9
#print axioms B_RAW.later_step
#raw_bench B_RAW.later_step 9
#print axioms B_PR.ipm_mix
#raw_bench B_PR.ipm_mix 9
#print axioms B_RAW.ipm_mix
#raw_bench B_RAW.ipm_mix 9
