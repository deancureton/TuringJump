module

public import TuringJump.OrderLanguage.TypedAssignmentFormula
public import TuringJump.OrderLanguage.CanonicalAssignmentExtension

/-! Finite pure-order range-extension alternations with shared arithmetic codes. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

/-- Binary slots are membership, truth, omega enumeration and assignment graph;
unary slots are validity and range ideal. -/
abbrev AssignmentBundle :=
  (Fin 4 × RelationParams 2) ⊕ (Fin 2 × RelationParams 1)

def assignmentBinary {α : Type} (b : AssignmentBundle → α) (i : Fin 4) :
    RelationParams 2 → α := fun j => b (Sum.inl (i,j))

def assignmentUnary {α : Type} (b : AssignmentBundle → α) (i : Fin 2) :
    RelationParams 1 → α := fun j => b (Sum.inr (i,j))

/-- The original finite assignment type, using one finite bundle of variables. -/
noncomputable def bundledAssignmentFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α) :
    Language.order.Formula α :=
  typedAssignmentFormula d s a m z (assignmentBinary b 0) (assignmentBinary b 1)
    (assignmentBinary b 2) (assignmentUnary b 0) (assignmentUnary b 1)
    (assignmentBinary b 3)

/-- The exact original extension formula between two bundled assignments. -/
noncomputable def bundledAssignmentExtensionFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (b c : AssignmentBundle → α) : Language.order.Formula α :=
  assignmentExtensionFormula d s a m z
    (assignmentBinary b 0) (assignmentBinary b 2)
    (assignmentBinary c 0) (assignmentBinary c 2)
    (assignmentUnary b 1) (assignmentUnary c 1)
    (assignmentBinary b 3) (assignmentBinary c 3)

/-- Each stage includes an arbitrary ambient degree in the next range ideal. All stages share the
original standard arithmetic parameters. -/
noncomputable def rangeExtensionFormula {α : Type} : ℕ →
    (RelationParams 1 → α) → (RelationParams 2 → α) →
    (RelationParams 3 → α) → (RelationParams 3 → α) → α →
    (AssignmentBundle → α) → Language.order.Formula α
  | 0, _, _, _, _, _, _ => ⊤
  | k+1, d, s, a, m, z, b =>
    let lift : α → (α ⊕ Unit) ⊕ AssignmentBundle := Sum.inl ∘ Sum.inl
    ((bundledAssignmentFormula (lift ∘ d) (lift ∘ s) (lift ∘ a) (lift ∘ m)
        (lift z) Sum.inr ⊓
      (bundledAssignmentExtensionFormula (lift ∘ d) (lift ∘ s) (lift ∘ a)
        (lift ∘ m) (lift z) (lift ∘ b) Sum.inr ⊓
      (decodedUnaryFormula (Sum.inr ∘ fun j => Sum.inr (1,j))
        (Sum.inl (Sum.inr ())) ⊓
       rangeExtensionFormula k (lift ∘ d) (lift ∘ s) (lift ∘ a) (lift ∘ m)
         (lift z) Sum.inr))).iExs AssignmentBundle).iAlls Unit

/-- Exact one-stage semantics. The new tuple is quantified over all assignments
of actual degrees to its finite coordinates. -/
theorem realize_rangeExtensionFormula_succ {α : Type}
    (k : ℕ) (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α)
    (w : α → ClassicalDegree) :
    (rangeExtensionFormula (k+1) d s a m z b).Realize w ↔
      ∀ y : ClassicalDegree, ∃ q : AssignmentBundle → ClassicalDegree,
        let lift : α → (α ⊕ Unit) ⊕ AssignmentBundle := Sum.inl ∘ Sum.inl
        let v := Sum.elim (Sum.elim w (fun _ : Unit => y)) q
        (bundledAssignmentFormula (lift ∘ d) (lift ∘ s) (lift ∘ a) (lift ∘ m)
          (lift z) Sum.inr).Realize v ∧
        (bundledAssignmentExtensionFormula (lift ∘ d) (lift ∘ s) (lift ∘ a)
          (lift ∘ m) (lift z) (lift ∘ b) Sum.inr).Realize v ∧
        decodedUnary (assignmentUnary q 1) y ∧
        (rangeExtensionFormula k (lift ∘ d) (lift ∘ s) (lift ∘ a) (lift ∘ m)
          (lift z) Sum.inr).Realize v := by
  simp only [rangeExtensionFormula,Formula.realize_iAlls,Formula.realize_iExs,
    Formula.realize_inf,realize_unaryCodeFormula]
  constructor
  · intro h y
    obtain ⟨q,hq⟩ := h (fun _ => y)
    exact ⟨q,hq⟩
  · intro h y
    obtain ⟨q,hq⟩ := h (y ())
    have hy : y = fun _ => y () := by funext u; cases u; rfl
    exact ⟨q,hy ▸ hq⟩

/-- Source7.2's three successive range-extension tests. -/
noncomputable def threeRangeExtensionFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α) :
    Language.order.Formula α := rangeExtensionFormula 3 d s a m z b

end TuringJump.OrderLanguage
