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
  P 0 ∗ P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9
  ⊢
  P 1 ∗ P 2 ∗ P 3 ∗ P 4 ∗ P 5 ∗ P 6 ∗ P 7 ∗ P 8 ∗ P 9 ∗ P 0 := by
  timed "tactic_us" => (iintro ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩; iframe)
end B_IPM

#print axioms B_IPM.q
#raw_bench B_IPM.q 3
