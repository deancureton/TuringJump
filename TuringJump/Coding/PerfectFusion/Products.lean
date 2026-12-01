module

public import TuringJump.Coding.PerfectFusion.Choice
public import TuringJump.Coding.PerfectFusion.TupleExtension
public import TuringJump.Computability.Oracle.Finite

/-! Actual localized product requirements in finite perfect fusion. The
requirements quantify over all real completions; their density is constructed
by finitely many simultaneous leaf extensions. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

open Forcing

def Compatible (p q : FusionCondition) : Prop :=
  ∃ r : FusionCondition, Refines r p ∧ Refines r q

def BranchThrough (p : FusionCondition) (X : Set ℕ) : Prop :=
  ∃ w ∈ p.leaves, InitialSegment w (setReal X)

def SeparatedThrough {k : ℕ} (p : FusionCondition) (X : Fin k → Set ℕ) : Prop :=
  ∀ i j, i ≠ j → ¬ ∃ w ∈ p.leaves,
    InitialSegment w (setReal (X i)) ∧ InitialSegment w (setReal (X j))

def MeetsProduct {k : ℕ} (X : Fin k → Set ℕ) (D : Set (Fin k → List Bool)) : Prop :=
  ∃ v ∈ D, ∀ i, InitialSegment (v i) (setReal (X i))

def GoodProduct {k : ℕ} (p : FusionCondition) (D : Set (Fin k → List Bool))
    (q : FusionCondition) : Prop :=
  Refines q p ∧ ∀ X : Fin k → Set ℕ, (∀ i, BranchThrough q (X i)) →
    SeparatedThrough p X → MeetsProduct X D

def productRequirement {k : ℕ} (p : FusionCondition) (D : Set (Fin k → List Bool)) :
    Set FusionCondition := {q | ¬ Compatible q p ∨ GoodProduct p D q}


end TuringJump.Coding.PerfectFusion
