module

public import TuringJump.OrderLanguage.ExtendableAssignmentFormula

/-! A fixed parameter-free binary pure-order candidate. Its raw satisfaction
theorem is syntactic; unconditional double-jump correctness remains separate. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

/-- All arithmetic/assignment parameters and both model-object names are bound. -/
abbrev DoubleJumpAssignmentWitnesses := ExtendableAssignmentParams ⊕ Fin 2

/-- The candidate uses the same original d/R names for model recognition, the assignment graph,
and the intrinsic degree-double-jump test. -/
noncomputable def doubleJumpAssignmentFormula : Language.order.Formula (Fin 2) :=
  let p : ExtendableAssignmentParams → Fin 2 ⊕ DoubleJumpAssignmentWitnesses :=
    Sum.inr ∘ Sum.inl
  let name : Fin 2 → Fin 2 ⊕ DoubleJumpAssignmentWitnesses := Sum.inr ∘ Sum.inr
  let d := p ∘ extendableDomain
  let r := assignmentBinary (p ∘ Sum.inr) 0
  let g := assignmentBinary (p ∘ Sum.inr) 3
  (extendableAssignmentFormula.relabel p ⊓
    (decodedBinaryFormula g (name 0) (Sum.inl 0) ⊓
    (decodedBinaryFormula g (name 1) (Sum.inl 1) ⊓
      (modelDegreeDoubleJumpFormula (0 : Fin 2) 1).relabel
        (Sum.elim name (Sum.elim d r))))).iExs DoubleJumpAssignmentWitnesses

/-- Exact raw satisfaction, with actual original degree parameters and names.
This asserts no comparison with the ambient double-jump operation. -/
theorem realize_doubleJumpAssignmentFormula (v : Fin 2 → ClassicalDegree) :
    doubleJumpAssignmentFormula.Realize v ↔
      ∃ w : ExtendableAssignmentParams → ClassicalDegree, ∃ name : Fin 2 → ClassicalDegree,
        extendableAssignmentFormula.Realize w ∧
        decodedBinary (assignmentBinary (w ∘ Sum.inr) 3) (name 0) (v 0) ∧
        decodedBinary (assignmentBinary (w ∘ Sum.inr) 3) (name 1) (v 1) ∧
        (modelDegreeDoubleJumpFormula (0 : Fin 2) 1).Realize
          (Sum.elim name (Sum.elim (w ∘ extendableDomain)
            (assignmentBinary (w ∘ Sum.inr) 0))) := by
  have body (q : DoubleJumpAssignmentWitnesses → ClassicalDegree) :
      (Sum.elim v q) ∘
        Sum.elim (Sum.inr ∘ Sum.inr : Fin 2 → Fin 2 ⊕ DoubleJumpAssignmentWitnesses)
          (Sum.elim ((Sum.inr ∘ Sum.inl) ∘ extendableDomain)
            (assignmentBinary ((Sum.inr ∘ Sum.inl) ∘ Sum.inr) 0)) =
      Sum.elim (q ∘ Sum.inr) (Sum.elim ((q ∘ Sum.inl) ∘ extendableDomain)
        (assignmentBinary ((q ∘ Sum.inl) ∘ Sum.inr) 0)) := by
    funext i
    rcases i with i | (i | i) <;> rfl
  simp only [doubleJumpAssignmentFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,realize_binaryCodeFormula,body]
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q ∘ Sum.inl,q ∘ Sum.inr,hq⟩
  · rintro ⟨w,name,h⟩
    exact ⟨Sum.elim w name,h⟩

end TuringJump.OrderLanguage
