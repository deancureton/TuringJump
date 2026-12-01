module

public import TuringJump.Degrees.Classical
public import TuringJump.Computability.RelativeCode.Basic
public import Mathlib.Data.Set.Countable

/-! # Countability of actual lower cones

A total characteristic oracle has a natural program index. Equality of the
indexed partial computations forces equality of their underlying sets.
No enumeration of arbitrary reals, or effective enumeration of total programs,
is assumed.
-/

@[expose] public section

namespace TuringJump

/-- All sets reducible to one fixed oracle form a countable collection. -/
theorem countable_setReducible (B : Set ℕ) :
    {A : Set ℕ | SetReducible A B}.Countable := by
  classical
  let S := {A : Set ℕ | SetReducible A B}
  have hex (A : S) : ∃ e : ℕ, RelativeCode.evalNat (oracle B) e = oracle A.1 :=
    (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp A.2
  choose index hindex using hex
  apply Set.countable_iff_exists_injective.mpr
  refine ⟨index, ?_⟩
  intro A C heq
  apply Subtype.ext
  apply oracle_injective
  rw [← hindex A, ← hindex C, heq]

namespace ClassicalDegree

/-- The lower cone below the degree of B consists precisely of degrees of
sets actually reducible to B. -/
theorem image_reducible_eq_Iic (B : Set ℕ) :
    ofSet '' {A : Set ℕ | SetReducible A B} = Set.Iic (ofSet B) := by
  ext a
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact hA
  · intro ha
    induction a using Quotient.inductionOn with
    | _ A => exact ⟨A, ha, rfl⟩

/-- Every classical degree lower cone is countable. -/
theorem countable_Iic (b : ClassicalDegree) : (Set.Iic b).Countable := by
  induction b using Quotient.inductionOn with
  | _ B =>
    change (Set.Iic (ofSet B)).Countable
    rw [← image_reducible_eq_Iic]
    exact (countable_setReducible B).image ofSet

end ClassicalDegree
end TuringJump
