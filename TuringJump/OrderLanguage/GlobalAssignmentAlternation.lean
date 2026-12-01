module

public import TuringJump.OrderLanguage.TypedAssignmentGraphRealization
public import TuringJump.Models.Elementary.NativeIdeal
public import TuringJump.OrderLanguage.AssignmentAlternationNormalization
public import TuringJump.OrderLanguage.GlobalAssignmentStage

/-! Relation-code bundles and finite alternations of global degree assignments. -/

@[expose] public section

namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding

/-- Pack the six original relation codes without changing any coordinate. -/
def assignmentBundleOfCodes (R S F : RelationCode 2) (V I : RelationCode 1)
    (G : RelationCode 2) : AssignmentBundle → ClassicalDegree :=
  Sum.elim (fun ij => ![R,S,F,G] ij.1 ij.2) (fun ij => ![V,I] ij.1 ij.2)


end TuringJump.OrderLanguage

namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding

/-- Every original assignment of the given global map passes every finite number of the actual
range-extension tests, retaining its original graph in each extension. -/
theorem globalAssignment_rangeExtensionFormula
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (k : ℕ) (b : AssignmentBundle → ClassicalDegree)
    (hCan : GlobalAssignmentData pi d E (assignmentBinary b 0) (assignmentBinary b 2)
      (assignmentUnary b 1) (assignmentBinary b 3)) :
    (rangeExtensionFormula k d s a m z b).Realize id := by
  induction k generalizing b with
  | zero => simp [rangeExtensionFormula]
  | succ k ih =>
    apply (realize_rangeExtensionFormula_succ_normalized k d s a m z b id E hz hs ha hm).mpr
    intro y
    obtain ⟨R,S,F,V,I,G,hCan',hTyped,hy,hExt⟩ :=
      exists_globalAssignment_stage pi d s a m z E hz hs ha hm
        (assignmentBinary b 0) (assignmentBinary b 2) (assignmentUnary b 1)
        (assignmentBinary b 3) hCan y
    let c := assignmentBundleOfCodes R S F V I G
    refine ⟨c,hTyped,hExt,hy,?_⟩
    exact ih c hCan'

/-- Actual typed bundles of the given global map containing any original countable degree family
pass the complete three-stage test (and indeed every finite depth). -/
theorem exists_globalAssignment_rangeExtensionFormula
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (D : Set ClassicalDegree) (hD : D.Countable) :
    ∃ b : AssignmentBundle → ClassicalDegree,
      GlobalAssignmentData pi d E (assignmentBinary b 0) (assignmentBinary b 2)
        (assignmentUnary b 1) (assignmentBinary b 3) ∧
      (bundledAssignmentFormula d s a m z b).Realize id ∧
      (∀ x ∈ D, decodedUnary (assignmentUnary b 1) (pi x)) ∧
      ∀ k : ℕ, (rangeExtensionFormula k d s a m z b).Realize id := by
  obtain ⟨R,S,F,V,I,G,hCan,hTyped,hContains⟩ :=
    exists_globalTypedAssignment pi d s a m z E hz hs ha hm D hD
  let b := assignmentBundleOfCodes R S F V I G
  refine ⟨b,hCan,hTyped,hContains,?_⟩
  intro k
  exact globalAssignment_rangeExtensionFormula pi d s a m z E hz hs ha hm k b hCan

end TuringJump.OrderLanguage
