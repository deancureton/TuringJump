module

public import TuringJump.Models.Abstract.DegreeInterpretation
public import TuringJump.Models.Abstract.DoubleJumpFormula

/-! # A finite intrinsic membership formula for the native degree second jump

This formula concerns represented model objects. It does not identify arbitrary
ambient degree inputs with their internal representatives.
-/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

/-- The exact set second jump is compared with the original target by both
native characteristic-set reductions. All arithmetic parameters are bound. -/
noncomputable def intrinsicDegreeDoubleJumpFormula {α : Type} (X Y : α) :
    membershipLanguage.Formula α :=
  (intrinsicDoubleJumpFormula (Sum.inl X) (Sum.inr ()) ⊓
    (intrinsicReductionFormula (Sum.inl Y) (Sum.inr ()) ⊓
      intrinsicReductionFormula (Sum.inr ()) (Sum.inl Y))).iExs Unit

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hmodel : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
include hR hmodel h hExt hLiteral

theorem intrinsicDegreeDoubleJumpFormula_model {α : Type} (X Y : α) (w : α → ℕ) :
    (intrinsicDegreeDoubleJumpFormula X Y).Realize w ↔
      ClassicalDegree.ofSet (modelTrace R f (w Y)) =
        ClassicalDegree.jump (ClassicalDegree.jump (ClassicalDegree.ofSet (modelTrace R f (w X)))) := by
  simp only [intrinsicDegreeDoubleJumpFormula,Formula.realize_iExs,Formula.realize_inf,
    intrinsicDoubleJumpFormula_model R hR hmodel h hExt hLiteral,
    intrinsicReductionFormula_model R hR hmodel h hExt hLiteral]
  change (∃ b : Unit → ℕ, modelTrace R f (b ()) = setJump (setJump (modelTrace R f (w X))) ∧
    SetReducible (modelTrace R f (w Y)) (modelTrace R f (b ())) ∧
    SetReducible (modelTrace R f (b ())) (modelTrace R f (w Y))) ↔ _
  rw [ClassicalDegree.jump_ofSet,ClassicalDegree.jump_ofSet,ClassicalDegree.ofSet_eq_iff]
  constructor
  · rintro ⟨b,hb,hYZ,hZY⟩
    rw [hb] at hYZ hZY
    exact ⟨hYZ,hZY⟩
  · rintro ⟨hYX,hXY⟩
    obtain ⟨U,_,hU⟩ := exists_modelReal_setJump R hR hmodel ω z A M (w X) h hExt hLiteral
    obtain ⟨V,_,hV⟩ := exists_modelReal_setJump R hR hmodel ω z A M U h hExt hLiteral
    rw [hU] at hV
    refine ⟨fun _ => V,hV,?_,?_⟩
    · simpa only [hV] using hYX
    · simpa only [hV] using hXY


end
end TuringJump.Models
