module

public import TuringJump.Models.Abstract.ReductionFormula
public import TuringJump.Models.Abstract.ArithmeticClosure

/-! Literal mutual reducibility for original represented real objects. -/
@[expose] public section
namespace TuringJump.Coding.AbstractDegreeObjects
open FirstOrder FirstOrder.Language TuringJump.Models

noncomputable def intrinsicEquivalenceFormula {α : Type} (X Y : α) :
    membershipLanguage.Formula α :=
  intrinsicReductionFormula X Y ⊓ intrinsicReductionFormula Y X

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem intrinsicEquivalenceFormula_model [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hm : ℕ ⊨ membershipTheory) {ω z A M : ℕ} {f : ℕ → ℕ}
    (h : Coding.MembershipSyntax.StandardOmegaWitness R ω z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    {α : Type} (X Y : α) (v : α → ℕ) :
    (intrinsicEquivalenceFormula X Y).Realize v ↔
      SetEquivalent (modelTrace R f (v X)) (modelTrace R f (v Y)) := by
  simp only [intrinsicEquivalenceFormula, Formula.realize_inf,
    intrinsicReductionFormula_model R hR hm h he ha]
  rfl

/-- Literal membership syntax naming the internal class of an original real. -/
noncomputable def degreeObjectFormula {α : Type} (ω X d : α) :
    membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl d)).iff
    (subsetFormula (Sum.inr ()) (Sum.inl ω) ⊓
      intrinsicEquivalenceFormula (Sum.inr ()) (Sum.inl X))).iAlls Unit

set_option linter.concreteInstances false in
theorem subsetFormula_model [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {α : Type} (X ω : α) (v : α → ℕ) :
    (subsetFormula X ω).Realize v ↔ modelReal R (v ω) (v X) := by
  simp only [subsetFormula, Formula.realize_iAlls, Formula.realize_imp,
    Models.memFormula_semantics hR,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hh u
    exact hh (fun _ => u)
  · intro hh u
    exact hh (u ())

set_option linter.concreteInstances false in
theorem degreeObjectFormula_model [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (hm : ℕ ⊨ membershipTheory) {ω₀ z A M : ℕ} {f : ℕ → ℕ}
    (h : Coding.MembershipSyntax.StandardOmegaWitness R ω₀ z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω₀,z,A,M])
    {α : Type} (ω X d : α) (v : α → ℕ) :
    (degreeObjectFormula ω X d).Realize v ↔
      ∀ U, R U (v d) ↔ modelReal R (v ω) U ∧
        SetEquivalent (modelTrace R f U) (modelTrace R f (v X)) := by
  simp only [degreeObjectFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_inf, intrinsicEquivalenceFormula_model R hR hm h he ha,
    subsetFormula_model R hR,
    Models.memFormula_semantics hR,
    Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro hh U
    exact hh (fun _ => U)
  · intro hh u
    exact hh (u ())

end TuringJump.Coding.AbstractDegreeObjects
