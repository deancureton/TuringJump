module

public import TuringJump.Coding.PerfectTrees.TreeCylinder

/-! Finite-prefix continuity of actual total oracle programs on a tree domain. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PerfectTree

open Forcing

/-- The actual path domain of the original prefix tree. -/
def PathThrough (T : Set (List Bool)) (X : Set ℕ) : Prop :=
  ∀ n, realPrefix (setReal X) n ∈ T

/-- Continuity in the cylinder basis, restricted to the original path domain. -/
def WordContinuousOn (T : Set (List Bool)) (F : Set ℕ → Set ℕ) : Prop :=
  ∀ X, PathThrough T X → ∀ n, ∃ m, ∀ Y, PathThrough T Y →
    InitialSegment (realPrefix (setReal X) m) (setReal Y) →
      InitialSegment (realPrefix (setReal (F X)) n) (setReal (F Y))


end TuringJump.Coding.PerfectTree
