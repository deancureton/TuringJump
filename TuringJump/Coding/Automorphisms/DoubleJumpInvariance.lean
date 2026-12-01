module

import TuringJump.Coding.GenericPrograms.DoubleJumpEquality
import TuringJump.Models.SourcePrograms.SelectedSourceArithmeticProgram
public import TuringJump.Degrees.Jump

/-! Unconditional double-jump invariance from the actually constructed arithmetic programs of the
original automorphism and its inverse. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree BinaryGeneric

private theorem doubleJump_invariance_of_arithmetic_programs
    (pi : ClassicalDegree ≃o ClassicalDegree) (A A' : Set ℕ) (c c' : RelativeCode)
    (hc : ∀ Y : Set ℕ, ArithmeticallyCohenGeneric A Y →
      TotalBinary (setJoin A Y) (Encodable.encode c) ∧
      ofSet (indexedSet (setJoin A Y) (Encodable.encode c)) = pi (ofSet Y))
    (hc' : ∀ Y : Set ℕ, ArithmeticallyCohenGeneric A' Y →
      TotalBinary (setJoin A' Y) (Encodable.encode c') ∧
      ofSet (indexedSet (setJoin A' Y) (Encodable.encode c')) = pi.symm (ofSet Y)) :
    ∀ a, pi (jump (jump a)) = jump (jump (pi a)) := by
  have hd (n : ℕ) : Dense (arithmeticRequirement A n) := wordDecision_dense _
  have ho (n : ℕ) : Open (arithmeticRequirement A n) := wordDecision_open _
  have hd' (n : ℕ) : Dense (arithmeticRequirement A' n) := wordDecision_dense _
  have ho' (n : ℕ) : Open (arithmeticRequirement A' n) := wordDecision_open _
  have hEval (Y : Set ℕ) (hY : ∀ n, Meets Y (arithmeticRequirement A n)) :
      c.eval (oracle (setJoin A Y)) = oracle (InsertionFunctional.functionalOutput A c Y) :=
    InsertionFunctional.eval_functionalOutput A Y c (hc Y (arithmeticGeneric_of_meets A Y hY)).1
  have hDegree (Y : Set ℕ) (hY : ∀ n, Meets Y (arithmeticRequirement A n)) :
      ofSet (InsertionFunctional.functionalOutput A c Y) = pi (ofSet Y) :=
    (hc Y (arithmeticGeneric_of_meets A Y hY)).2
  have hEval' (Y : Set ℕ) (hY : ∀ n, Meets Y (arithmeticRequirement A' n)) :
      c'.eval (oracle (setJoin A' Y)) = oracle (InsertionFunctional.functionalOutput A' c' Y) :=
    InsertionFunctional.eval_functionalOutput A' Y c' (hc' Y (arithmeticGeneric_of_meets A' Y hY)).1
  have hDegree' (Y : Set ℕ) (hY : ∀ n, Meets Y (arithmeticRequirement A' n)) :
      ofSet (InsertionFunctional.functionalOutput A' c' Y) = pi.symm (ofSet Y) :=
    (hc' Y (arithmeticGeneric_of_meets A' Y hY)).2
  exact (generic_program_cone_and_doubleJump_invariance pi A A' c c'
    (InsertionFunctional.functionalOutput A c) (InsertionFunctional.functionalOutput A' c')
    (arithmeticRequirement A) (arithmeticRequirement A') hd ho hd' ho'
    hEval hDegree hEval' hDegree').2.2.1


/-- Every original classical-degree automorphism preserves the double jump.
Both original generic-input programs are constructed, not supplied as premises. -/
theorem automorphism_doubleJump (pi : ClassicalDegree ≃o ClassicalDegree) :
    ∀ a, pi (jump (jump a)) = jump (jump (pi a)) := by
  obtain ⟨A,c,hc⟩ := Models.DefinabilityName.CanonicalCollapse.exists_arithmetic_generic_program pi
  obtain ⟨A',c',hc'⟩ := Models.DefinabilityName.CanonicalCollapse.exists_arithmetic_generic_program pi.symm
  exact doubleJump_invariance_of_arithmetic_programs pi A A' c c' hc hc'

end TuringJump.Coding
