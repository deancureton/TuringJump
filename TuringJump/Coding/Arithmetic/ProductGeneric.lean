module

public import TuringJump.Cohen.ProductGeneric
public import TuringJump.Coding.Arithmetic.GenericPerfectTree

/-! Relative factors of arithmetic Cohen generics, and the actual perfect tree
computed by one factor over the original base and all other factors. -/

@[expose] public section
namespace TuringJump.Coding

namespace ArithmeticallyCohenGeneric

theorem join_left {A X Y : Set ℕ} (h : ArithmeticallyCohenGeneric A (setJoin X Y)) :
    ArithmeticallyCohenGeneric A X := fun n => (h n).join_left

theorem join_right {A X Y : Set ℕ} (h : ArithmeticallyCohenGeneric A (setJoin X Y)) :
    ArithmeticallyCohenGeneric A Y := fun n => (h n).join_right

/-- The relative base's jumps are computed by the same supplied factor.
The actual generic jump identity supplies the required base reductions. -/
theorem join_right_relative {A X Y : Set ℕ}
    (h : ArithmeticallyCohenGeneric A (setJoin X Y)) :
    ArithmeticallyCohenGeneric (setJoin A X) Y := by
  intro n
  exact ((h n).join_right_relative).of_setReducible
    (h.join_left.iteratedJump_join_equivalent n).1

theorem join_left_relative {A X Y : Set ℕ}
    (h : ArithmeticallyCohenGeneric A (setJoin X Y)) :
    ArithmeticallyCohenGeneric (setJoin A Y) X := by
  intro n
  exact ((h n).join_left_relative).of_setReducible
    (h.join_right.iteratedJump_join_equivalent n).1

end ArithmeticallyCohenGeneric

open PerfectFusion Forcing

attribute [local instance] Classical.propDecidable in
/-- Source Step1: the first factor computes an actual perfect tree whose every
finite distinct tuple is mutually arithmetic generic over the original base
joined with the entire second factor. That factor may itself be a finite join. -/
theorem arithmeticGeneric_factor_perfect_tree {A X Y : Set ℕ}
    (h : ArithmeticallyCohenGeneric A (setJoin X Y)) :
    ∃ T : Set (List Bool), [] ∈ T ∧ PerfectTree.PrefixTree T ∧
      PerfectTree.PerfectSplitting T ∧
      ComputableIn {oracle X} (fun σ : List Bool => decide (σ ∈ T)) ∧
      ∀ k (Z : Fin k → Set ℕ), Function.Injective Z →
        (∀ i n, realPrefix (setReal (Z i)) n ∈ T) →
        ∀ r, ProductCohenGeneric (jumpOracle r (setJoin A Y)) Z :=
  arithmeticGeneric_mutually_generic_perfect_tree h.join_left_relative

end TuringJump.Coding
