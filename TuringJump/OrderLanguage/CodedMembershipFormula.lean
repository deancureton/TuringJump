module

public import TuringJump.OrderLanguage.MembershipInterpretation
public import TuringJump.OrderLanguage.FunctionFormula

/-! # Realized finite pure-order interpretations of countable membership models -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

abbrev MembershipParams := RelationParams 1 ⊕ RelationParams 2


noncomputable def membershipDomainTemplate : Language.order.Formula (MembershipParams ⊕ Unit) :=
  decodedUnaryFormula (fun i => Sum.inl (Sum.inl i)) (Sum.inr ())

noncomputable def membershipRelationTemplate : Language.order.Formula (MembershipParams ⊕ Fin 2) :=
  decodedBinaryFormula (fun i => Sum.inl (Sum.inr i)) (Sum.inr 0) (Sum.inr 1)

/-- Translate any fixed membership formula using exactly twenty degree
parameters. No join, jump, membership or arithmetic symbol enters the output. -/
noncomputable def codedMembershipFormula {α : Type} (φ : Language.order.Formula α) :
    Language.order.Formula (α ⊕ MembershipParams) :=
  MembershipInterpretation.translate membershipDomainTemplate membershipRelationTemplate φ

theorem realize_codedMembershipFormula {α : Type} {M : Type*}
    [Language.order.Structure M] (e : M ↪ ClassicalDegree)
    (domain : RelationCode 1) (membership : RelationCode 2)
    (hd : ∀ x, decodedUnary domain x ↔ ∃ a, e a = x)
    (hr : ∀ a : Fin 2 → M, decodedBinary membership (e (a 0)) (e (a 1)) ↔
      Structure.RelMap (L := Language.order) orderRel.le a)
    (φ : Language.order.Formula α) (v : α → M) :
    (codedMembershipFormula φ).Realize
      (Sum.elim (e ∘ v) (Sum.elim domain membership)) ↔ φ.Realize v := by
  apply MembershipInterpretation.realize_translate
  · intro x
    rw [membershipDomainTemplate,realize_unaryCodeFormula]
    exact hd x
  · intro a
    rw [membershipRelationTemplate,realize_binaryCodeFormula]
    exact hr a


end TuringJump.OrderLanguage
