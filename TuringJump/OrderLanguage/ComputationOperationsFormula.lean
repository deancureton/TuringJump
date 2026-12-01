module

public import TuringJump.Coding.Arithmetic.ComputationOperations
public import TuringJump.OrderLanguage.PairingFormula
public import TuringJump.OrderLanguage.FunctionFormula

/-! # Pure-order templates for the four arithmetic computation builtins -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

private theorem realize_unary {α : Type} (p : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula p x).Realize w ↔ Coding.decodedUnary (w ∘ p) (w x) := by
  simp only [decodedUnaryFormula,Formula.realize_relabel,Coding.decodedUnary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun _ : Fin 1 => x) p =
      Sum.elim (fun _ => w x) (w ∘ p) := by
    funext i; cases i <;> rfl
  rw [h]

private theorem realize_binary {α : Type} (p : RelationParams 2 → α) (x y : α)
    (w : α → ClassicalDegree) :
    (decodedBinaryFormula p x y).Realize w ↔ Coding.decodedBinary (w ∘ p) (w x) (w y) := by
  simp only [decodedBinaryFormula,Formula.realize_relabel,Coding.decodedBinary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun i : Fin 2 => if i = 0 then x else y) p =
      Sum.elim (fun i => if i = 0 then w x else w y) (w ∘ p) := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply,Sum.elim_inl]; split <;> rfl
    | inr i => rfl
  rw [h]

/-- Literal builtin formulas, for variables chosen independently of all models. -/
noncomputable def computationBuiltinFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α)
    (i : Fin 4) (x y : α) : Language.order.Formula α :=
  if i = 0 then normalizedBinaryFormula d s x y
  else if i = 1 then decodedUnaryFormula d x ⊓ (decodedUnaryFormula d y ⊓
    ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ()) ⊓
      pairingFormula (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
        (Sum.inl y) (Sum.inr ()) (Sum.inl x)).iExs Unit))
  else if i = 2 then decodedUnaryFormula d x ⊓ (decodedUnaryFormula d y ⊓
    ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ()) ⊓
      pairingFormula (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
        (Sum.inr ()) (Sum.inl y) (Sum.inl x)).iExs Unit))
  else decodedUnaryFormula d x ⊓ (decodedUnaryFormula d y ⊓
    ((decodedUnaryFormula U x ⊓ decodedBinaryFormula s z y) ⊔
      ((decodedUnaryFormula U x).not ⊓ (Term.var y).equal (Term.var z))))

/-- Unconditional exact semantics for every valuation, including off-domain values. -/
theorem realize_computationBuiltinFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α)
    (i : Fin 4) (x y : α) (w : α → ClassicalDegree) :
    (computationBuiltinFormula d s a m z U i x y).Realize w ↔
      Coding.ComputationBuiltinGraph (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
        (w z) (w ∘ U) i (w x) (w y) := by
  fin_cases i
  · exact realize_normalizedBinaryFormula d s x y w
  · simp [computationBuiltinFormula,Coding.ComputationBuiltinGraph,
      realize_unary,realize_pairingFormula,Function.comp_def]
    intro _ _
    constructor
    · rintro ⟨v,hv⟩; exact ⟨v (),hv⟩
    · rintro ⟨t,ht⟩; exact ⟨fun _ => t,ht⟩
  · simp [computationBuiltinFormula,Coding.ComputationBuiltinGraph,
      realize_unary,realize_pairingFormula,Function.comp_def]
    intro _ _
    constructor
    · rintro ⟨v,hv⟩; exact ⟨v (),hv⟩
    · rintro ⟨t,ht⟩; exact ⟨fun _ => t,ht⟩
  · simp [computationBuiltinFormula,Coding.ComputationBuiltinGraph,
      realize_unary,realize_binary]

/-- The recognized domain as a one-place template for restricted quantifiers. -/
noncomputable def computationDomainTemplate {α : Type} (d : RelationParams 1 → α) :
    Language.order.Formula (α ⊕ Unit) :=
  decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())

theorem realize_computationDomainTemplate {α : Type} (d : RelationParams 1 → α)
    (w : α → ClassicalDegree) (x : ClassicalDegree) :
    (computationDomainTemplate d).Realize (Sum.elim w (fun _ => x)) ↔
      Coding.decodedUnary (w ∘ d) x := by
  rw [computationDomainTemplate,realize_unary]
  rfl

/-- Two argument places are kept separate from the chosen parameter variables. -/
noncomputable def computationBuiltinTemplate {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α)
    (i : Fin 4) : Language.order.Formula (α ⊕ Fin 2) :=
  computationBuiltinFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
    (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) (Sum.inl ∘ U) i (Sum.inr 0) (Sum.inr 1)

/-- Three argument places for the actual square pairing template. -/
noncomputable def computationPairingTemplate {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) : Language.order.Formula (α ⊕ Fin 3) :=
  pairingFormula (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
    (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)

theorem realize_computationBuiltinTemplate {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α)
    (i : Fin 4) (w : α → ClassicalDegree) (v : Fin 2 → ClassicalDegree) :
    (computationBuiltinTemplate d s a m z U i).Realize (Sum.elim w v) ↔
      Coding.ComputationBuiltinGraph (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
        (w z) (w ∘ U) i (v 0) (v 1) := by
  rw [computationBuiltinTemplate,realize_computationBuiltinFormula]
  rfl

theorem realize_computationPairingTemplate {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (w : α → ClassicalDegree) (v : Fin 3 → ClassicalDegree) :
    (computationPairingTemplate d s a m).Realize (Sum.elim w v) ↔
      Coding.PairingGraph (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m) (v 0) (v 1) (v 2) := by
  rw [computationPairingTemplate,realize_pairingFormula]
  rfl


end TuringJump.OrderLanguage
