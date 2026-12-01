module

public import TuringJump.Models.Abstract.PrimitiveEvaluation
public import TuringJump.Models.Intrinsic.OracleEvaluationFormula
public import TuringJump.Coding.Abstract.ComputationOperations

/-! # Actual intrinsic oracle computation soundness for arbitrary standard models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode Coding.MembershipSyntax

set_option linter.concreteInstances false in
/-- Every recognized finite computation in an arbitrary represented standard
membership model agrees with the original native oracle evaluator. -/
theorem intrinsicEvaluationWithArithmetic_sound [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    {α : Type} (c : PrimitiveCode) (ω z a m Y x y : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w) :
    (intrinsicEvaluationWithArithmeticFormula c ω z a m Y x y).Realize w →
      ∃ i j, w x = f i ∧ w y = f j ∧
        j = eval (characteristic {n | R (f n) (w Y)}) c i := by
  apply realize_primitiveEvaluationFormula_sound R hR c ω z _ _ x y w f h.2.2.2.1
    (fun x => (h.2.2.2.2.2 x).trans (exists_congr (fun n => eq_comm))) h.2.2.1.symm
    (characteristic {n | R (f n) (w Y)})
  · exact intrinsicBuiltinTemplate_model R hR ω z a m Y w h hExt hLiteral .zero (fun _ _ => 0)
  · exact numericPairingFormula_model R hR ω z a m w h hExt hLiteral

end TuringJump.Models
