module

public import TuringJump.OrderLanguage.AssignmentExtension
public import TuringJump.OrderLanguage.ModelTraceComparison
public import TuringJump.Coding.Native.AssignmentGraph

/-! # Actual finite extensions of canonical assignments

Cross-model equality compares native trace degrees, not model-object codes.
-/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax

noncomputable def assignmentExtensionFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R₀ F₀ R₁ F₁ : RelationParams 2 → α)
    (I₀ I₁ : RelationParams 1 → α) (G₀ G₁ : RelationParams 2 → α) : Language.order.Formula α :=
  localAssignmentExtensionFormula
    (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₀) (Sum.inr ()))
    (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R₁) (Sum.inr ()))
    (modelTraceEquivalentFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
      (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
      (Sum.inl ∘ R₀) (Sum.inl ∘ F₀) (Sum.inr (0 : Fin 2))
      (Sum.inl ∘ R₁) (Sum.inl ∘ F₁) (Sum.inr 1)) I₀ I₁ G₀ G₁


end TuringJump.OrderLanguage
