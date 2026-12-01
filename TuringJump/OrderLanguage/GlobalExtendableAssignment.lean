module

public import TuringJump.OrderLanguage.ExtendableAssignmentFormula
public import TuringJump.OrderLanguage.GlobalAssignmentAlternation

/-! Actual complete finite assignments for any given global degree automorphism. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding

/-- The complete recognizer has an actual instance of the original global map on a model
containing any countable degree family. No model input is required. -/
theorem exists_global_extendableAssignmentFormula_parameters
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (D : Set ClassicalDegree) (hD : D.Countable) :
    ∃ w : ExtendableAssignmentParams → ClassicalDegree,
      extendableAssignmentFormula.Realize w ∧
      (∀ x ∈ D, decodedUnary (assignmentUnary (w ∘ Sum.inr) 1) (pi x)) ∧
      ∃ E : ℕ ≃ DecodedDomain (w ∘ extendableDomain),
        (E 0).val = w extendableZero ∧
        (∀ i j, decodedBinary (w ∘ extendableSuccessor) (E i).val (E j).val ↔ j = i+1) ∧
        (∀ i j k, decodedTernary (w ∘ extendableAddition) (E i).val (E j).val (E k).val ↔ k = i+j) ∧
        (∀ i j k, decodedTernary (w ∘ extendableMultiplication) (E i).val (E j).val (E k).val ↔ k = i*j) ∧
        GlobalAssignmentData pi (w ∘ extendableDomain) E
          (assignmentBinary (w ∘ Sum.inr) 0) (assignmentBinary (w ∘ Sum.inr) 2)
          (assignmentUnary (w ∘ Sum.inr) 1) (assignmentBinary (w ∘ Sum.inr) 3) := by
  obtain ⟨d,s,a,m,z,hA⟩ := exists_standard_arithmetic_code
  have hArith := (realize_arithmeticAxiomsFormula d s a m z).mpr hA
  obtain ⟨E,hz,hs,ha,hm⟩ := standard_arithmetic_of_realize d s a m z hArith
  obtain ⟨b,hGlobal,hTyped,hContains,hStages⟩ :=
    exists_globalAssignment_rangeExtensionFormula pi d s a m z E hz hs ha hm D hD
  let w : ExtendableAssignmentParams → ClassicalDegree :=
    Sum.elim (arithmeticValuation d s a m z) b
  refine ⟨w,?_,hContains,E,hz,hs,ha,hm,hGlobal⟩
  apply Formula.realize_inf.mpr
  refine ⟨?_,Formula.realize_inf.mpr ⟨?_,?_⟩⟩
  · rw [Formula.realize_relabel]
    exact hArith
  · exact (bundledAssignmentFormula_context extendableDomain extendableSuccessor
      extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mpr hTyped
  · exact (rangeExtensionFormula_context 3 extendableDomain extendableSuccessor
      extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mpr (hStages 3)

end TuringJump.OrderLanguage
