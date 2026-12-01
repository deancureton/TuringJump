module

public import TuringJump.Coding.Internal.DegreeMapSyntax

/-! Literal recognition of the entire internal degree domain. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.AbstractDegreeObjects
open FirstOrder FirstOrder.Language TuringJump.Models

/-- Every member is the degree class of some real, and every such class occurs. -/
noncomputable def allDegreeObjectsFormula {α : Type} (ω D : α) :
    membershipLanguage.Formula α :=
  Formula.iAlls Unit ((memFormula (Sum.inr ()) (Sum.inl D)).iff
    (Formula.iExs Unit (subsetFormula (Sum.inr ()) (Sum.inl (Sum.inl ω)) ⊓
      degreeObjectFormula (Sum.inl (Sum.inl ω)) (Sum.inr ())
        (Sum.inl (Sum.inr ())))))

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hm : ℕ ⊨ membershipTheory) {ω₀ z A M : ℕ} {f : ℕ → ℕ}
    (h : MembershipSyntax.StandardOmegaWitness R ω₀ z f)
    (he : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
    (ha : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω₀,z,A,M])
include hR hm h he ha

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem allDegreeObjectsFormula_model {α : Type} (ω D : α) (v : α → ℕ)
    (hω : v ω = ω₀) :
    (allDegreeObjectsFormula ω D).Realize v ↔
      ∀ d, R d (v D) ↔ ∃ X, modelReal R ω₀ X ∧
        d = degreeObject R hR hm h ha X := by
  simp only [allDegreeObjectsFormula, Formula.realize_iAlls, Formula.realize_iff,
    Formula.realize_iExs, Formula.realize_inf,
    Models.memFormula_semantics hR, subsetFormula_model R hR,
    degreeObjectFormula_model R hR hm h he ha, Sum.elim_inl, Sum.elim_inr, hω]
  constructor
  · intro hh d
    constructor
    · intro hd
      obtain ⟨b,hb,hc⟩ := (hh (fun _ => d)).mp hd
      exact ⟨b (),hb,degreeObject_unique R hR hm h ha _ _ hc⟩
    · rintro ⟨X,hX,rfl⟩
      exact (hh (fun _ => degreeObject R hR hm h ha X)).mpr
        ⟨fun _ => X,hX,mem_degreeObject R hR hm h ha X⟩
  · intro hh b
    constructor
    · intro hd
      obtain ⟨X,hX,hX'⟩ := (hh (b ())).mp hd
      exact ⟨fun _ => X,hX,hX' ▸ mem_degreeObject R hR hm h ha X⟩
    · rintro ⟨c,hc,hd⟩
      exact (hh (b ())).mpr ⟨c (),hc,degreeObject_unique R hR hm h ha _ _ hd⟩


end
end TuringJump.Coding.AbstractDegreeObjects
