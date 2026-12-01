module

public import TuringJump.Models.Abstract.PrimitiveCompleteness
public import TuringJump.Coding.Abstract.OmegaUniqueness

/-! # Intrinsic oracle interpretation in arbitrary standard models, with all names bound -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode Coding.MembershipSyntax

set_option linter.concreteInstances false in
theorem intrinsicOracleEvaluationFormula_model [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hmodel : ℕ ⊨ membershipTheory)
    {ω z a m : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    {α : Type} (c : PrimitiveCode) (Y x y : α) (w : α → ℕ) :
    (intrinsicOracleEvaluationFormula c Y x y).Realize w ↔
      ∃ i j, w x = f i ∧ w y = f j ∧
        j = eval (characteristic {n | R (f n) (w Y)}) c i := by
  simp only [intrinsicOracleEvaluationFormula,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨hω,hz⟩ := arithmeticGraphAxioms_names R hR
      (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.elim w b) hb
    have hstd := h.rebase R hR hExt hω hz
    exact (intrinsicEvaluationWithArithmetic_iff R hR hmodel c
      (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
      (Sum.inl Y) (Sum.inl x) (Sum.inl y) (Sum.elim w b) hstd hExt hb).mp he
  · intro he
    let b : Fin 4 → ℕ := ![ω,z,a,m]
    have hb : (arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 4))
        (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)).Realize (Sum.elim w b) :=
      (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 Sum.inr (Sum.elim w b)).mp hLiteral
    exact ⟨b,hb,(intrinsicEvaluationWithArithmetic_iff R hR hmodel c
      (Sum.inr (0 : Fin 4)) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3)
      (Sum.inl Y) (Sum.inl x) (Sum.inl y) (Sum.elim w b) h hExt hb).mpr he⟩

end TuringJump.Models
