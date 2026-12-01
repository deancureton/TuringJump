module

public import TuringJump.OrderLanguage.AssignmentPersistentSemantics

/-! An actual finite pure-order recognizer with constructed standard arithmetic
and an externally persistent extension of the original native assignment. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding ClassicalDegree

abbrev ExtendableAssignmentParams := ArithmeticParams ⊕ AssignmentBundle

def extendableDomain : RelationParams 1 → ExtendableAssignmentParams :=
  Sum.inl ∘ Sum.inl ∘ Sum.inl

def extendableSuccessor : RelationParams 2 → ExtendableAssignmentParams :=
  Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ Sum.inl

def extendableAddition : RelationParams 3 → ExtendableAssignmentParams :=
  Sum.inl ∘ Sum.inr ∘ Sum.inl

def extendableMultiplication : RelationParams 3 → ExtendableAssignmentParams :=
  Sum.inl ∘ Sum.inr ∘ Sum.inr

def extendableZero : ExtendableAssignmentParams :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr ())))

/-- All displayed predicates are finite pure-order formulas; the shared
arithmetic coordinates themselves must pass the actual standardness test. -/
noncomputable def extendableAssignmentFormula :
    Language.order.Formula ExtendableAssignmentParams :=
  arithmeticAxiomsFormula.relabel Sum.inl ⊓
    (bundledAssignmentFormula extendableDomain extendableSuccessor
      extendableAddition extendableMultiplication extendableZero Sum.inr ⊓
     threeRangeExtensionFormula extendableDomain extendableSuccessor
      extendableAddition extendableMultiplication extendableZero Sum.inr)

/-- Every satisfying original valuation constructs standard arithmetic and
an actual persistent successor preserving its entire original native map.
This is not a global-extension theorem. -/
theorem extendableAssignmentFormula_constructs_persistentExtension
    (w : ExtendableAssignmentParams → ClassicalDegree)
    (h : extendableAssignmentFormula.Realize w) :
    let d := w ∘ extendableDomain
    let s := w ∘ extendableSuccessor
    let a := w ∘ extendableAddition
    let m := w ∘ extendableMultiplication
    let z := w extendableZero
    let b := w ∘ Sum.inr
    ∃ E : ℕ ≃ DecodedDomain d,
      (E 0).val = z ∧
      (∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1) ∧
      (∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j) ∧
      (∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j) ∧
      ∃ (B : NativeAssignmentData d E b),
      ∃ (c : AssignmentBundle → ClassicalDegree) (C : NativeAssignmentData d E c),
      ∃ hBC : (B.native : Set ClassicalDegree) ⊆ C.native,
      ∃ rho : C.native ≃o C.native, Persistent rho ∧
        (∀ x : C.native, (rho x).val = (C.toRange x).val) ∧
        ∀ x : B.native, (rho ⟨x.val,hBC x.property⟩).val = (B.toRange x).val := by
  obtain ⟨hArith,hTyped,hThree⟩ := Formula.realize_inf.mp h |>.imp_right Formula.realize_inf.mp
  have hw : w ∘ Sum.inl = arithmeticValuation (w ∘ extendableDomain)
      (w ∘ extendableSuccessor) (w ∘ extendableAddition)
      (w ∘ extendableMultiplication) (w extendableZero) := by
    funext i
    rcases i with (i | (i | u)) | (i | i) <;> rfl
  have hA : arithmeticAxiomsFormula.Realize
      (arithmeticValuation (w ∘ extendableDomain) (w ∘ extendableSuccessor)
        (w ∘ extendableAddition) (w ∘ extendableMultiplication) (w extendableZero)) := by
    rw [Formula.realize_relabel] at hArith
    rwa [hw] at hArith
  obtain ⟨E,hz,hs,ha,hm⟩ := standard_arithmetic_of_realize
    (w ∘ extendableDomain) (w ∘ extendableSuccessor) (w ∘ extendableAddition)
    (w ∘ extendableMultiplication) (w extendableZero) hA
  have hT := (bundledAssignmentFormula_context extendableDomain extendableSuccessor
    extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mp hTyped
  have hR := (rangeExtensionFormula_context 3 extendableDomain extendableSuccessor
    extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mp hThree
  exact ⟨E,hz,hs,ha,hm,exists_persistent_nativeExtension_of_threeRangeFormula
    (w ∘ extendableDomain) (w ∘ extendableSuccessor) (w ∘ extendableAddition)
    (w ∘ extendableMultiplication) (w extendableZero) E hz hs ha hm
    (w ∘ Sum.inr) hT hR⟩

end TuringJump.OrderLanguage
