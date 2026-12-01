module

public import TuringJump.Cohen.IdealIntersection
public import TuringJump.Coding.Arithmetic.Genericity

/-! Actual source5.4--5.5 principal-ideal algebra for a given global map.
No representation programme or additional pointwise action is constructed. -/

@[expose] public section
namespace TuringJump.Coding.InsertionFunctional
open ClassicalDegree CohenInsertion

theorem common_lower_insertion_degrees_iff {Y G H : Set ℕ}
    (hg : CohenGeneric Y (setJoin G H)) (x : ClassicalDegree) :
    (x ≤ ofSet (setJoin (insertSet Y G) G) ∧
      x ≤ ofSet (setJoin (insertSet Y H) H)) ↔ x ≤ ofSet Y := by
  induction x using Quotient.inductionOn with
  | h X => exact common_lower_insertions_iff (X := X) hg


/-- An actual arithmetic-generic triple supplies the source's original
relative genericity, with no separate mask infinitude assumption. -/
theorem cohenGeneric_masks_of_arithmeticTriple {A Y G H : Set ℕ}
    (hg : ArithmeticallyCohenGeneric A (setJoin Y (setJoin G H))) :
    CohenGeneric Y (setJoin G H) :=
  (hg 0).join_right_relative.of_setReducible (setReducible_setJoin_right A Y)

end TuringJump.Coding.InsertionFunctional
