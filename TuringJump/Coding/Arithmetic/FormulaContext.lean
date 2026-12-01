module

public import TuringJump.Coding.Abstract.ArithmeticRecognition
public import TuringJump.Coding.Abstract.NaturalFunctions

/-! # Transporting literal arithmetic data through finite parameter contexts -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem arithmeticGraphAxioms_context [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    {α β : Type} (ω z a m : α) (r : α → β) (v : β → ℕ) :
    (arithmeticGraphAxiomsFormula ω z a m).Realize (v ∘ r) ↔
      (arithmeticGraphAxiomsFormula (r ω) (r z) (r a) (r m)).Realize v := by
  simp [arithmeticGraphAxiomsFormula,literalAdditionAxiomsFormula,literalMultiplicationAxiomsFormula,
    binaryGraphFunctionalFormula_model R hR,additionBaseFormula,additionStepFormula,
    multiplicationBaseFormula,multiplicationStepFormula,Formula.realize_relabel,
    Formula.realize_iAlls,Formula.realize_inf,Formula.realize_imp,
    Formula.realize_iInf,ternarySelectionFormula_model R hR,successorFormula_model R hR,
    Models.memFormula_semantics hR,emptyObjectFormula,Function.comp_def]
  intros
  exact iff_of_eq (congrArg (fun e : Empty → ℕ =>
    (emptyB (0 : Fin 1)).Realize e (fun _ => v (r z))) (Subsingleton.elim _ _))

end TuringJump.Coding.MembershipSyntax
