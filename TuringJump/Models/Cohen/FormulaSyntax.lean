module

public import TuringJump.Models.Cohen.AtomicForcing

/-! Finite pure membership formulas with indexed free variables and one final
bound-variable position. The constructors are membership, equality, falsity,
conjunction, negation, and universal quantification. -/

public section
namespace TuringJump.Models.CodedCohen
open TuringJump.Models

/-- Finite pure membership syntax with n free variables; the bound variable is last. -/
inductive Formula : Nat → Type
  | mem {n : Nat} (i j : Fin n) : Formula n
  | eq {n : Nat} (i j : Fin n) : Formula n
  | falsum {n : Nat} : Formula n
  | and {n : Nat} (φ ψ : Formula n) : Formula n
  | neg {n : Nat} (φ : Formula n) : Formula n
  | all {n : Nat} (φ : Formula (n + 1)) : Formula n


end TuringJump.Models.CodedCohen
