module

public import TuringJump.Models.Intrinsic.ComputationOperations

/-! # Oracle evaluation without named arithmetic or graph parameters -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode

noncomputable def intrinsicEvaluationWithArithmeticFormula {α : Type}
    (c : Coding.PrimitiveCode) (ω z a m Y x y : α) : membershipLanguage.Formula α :=
  primitiveEvaluationFormula c ω z (intrinsicBuiltinTemplate ω z a m Y)
    (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)) x y

theorem realize_intrinsicEvaluationWithArithmeticFormula {α : Type}
    (c : Coding.PrimitiveCode) (ω z a m Y x y : α) (w : α → SetUniverse)
    (h : (arithmeticGraphAxiomsFormula ω z a m).Realize w) :
    (intrinsicEvaluationWithArithmeticFormula c ω z a m Y x y).Realize w ↔
      ∃ i j, w x = finiteOrdinal i ∧ w y = finiteOrdinal j ∧
        j = eval (characteristic (setTrace (w Y).value)) c i := by
  obtain ⟨hω,hz,_⟩ := ((realize_arithmeticGraphAxiomsFormula ω z a m w).mp h).recognize _ _ _ _
  exact realize_primitiveEvaluationFormula c ω z _ _ x y w hω hz _
    (intrinsicBuiltinTemplate_spec ω z a m Y w h .zero (fun _ _ => 0))
    (numericPairingFormula_spec ω z a m w h)

/-- All four standard arithmetic objects are existentially bound and literally
recognized. Only the oracle, input and output remain free. -/
noncomputable def intrinsicOracleEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (Y x y : α) : membershipLanguage.Formula α :=
  (arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) ⊓
    intrinsicEvaluationWithArithmeticFormula c (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
      (Sum.inl Y) (Sum.inl x) (Sum.inl y)).iExs (Fin 4)


end TuringJump.Models
