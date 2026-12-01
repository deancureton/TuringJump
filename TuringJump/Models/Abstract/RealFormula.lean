module

public import TuringJump.Models.Abstract.ArithmeticClosure
public import TuringJump.Coding.Abstract.OmegaUniqueness

/-! # Intrinsic realness in arbitrary represented membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.MembershipSyntax

/-- Only the real name is free; omega is recognized internally. -/
noncomputable def intrinsicRealFormula {α : Type} (X : α) : membershipLanguage.Formula α :=
  ((standardOmegaFormula.relabel (fun _ : Fin 1 => (Sum.inr () : α ⊕ Unit))) ⊓
    subsetFormula (Sum.inl X) (Sum.inr ())).iExs Unit

set_option linter.concreteInstances false in
/-- Generic subset semantics needs only the interpretation of membership. -/
theorem subsetFormula_model [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    {α : Type} (X Y : α) (w : α → ℕ) :
    (subsetFormula X Y).Realize w ↔ ∀ u, R u (w X) → R u (w Y) := by
  simp only [subsetFormula, Formula.realize_iAlls, Formula.realize_imp,
    Models.memFormula_semantics hR, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h u; exact h (fun _ => u)
  · intro h v; exact h (v ())

set_option linter.concreteInstances false in
/-- Extensionality identifies the internally bound omega with the original one.
No arithmetic or full-theory hypothesis is required. -/
theorem intrinsicRealFormula_model [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    {α : Type} (X : α) (w : α → ℕ) {ω z : ℕ} {f : ℕ → ℕ}
    (hStd : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) :
    (intrinsicRealFormula X).Realize w ↔ modelReal R ω (w X) := by
  simp only [intrinsicRealFormula, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, subsetFormula_model R hR, Sum.elim_inl, Sum.elim_inr]
  have hv (v : Unit → ℕ) :
      Sum.elim w v ∘ (fun _ : Fin 1 => (Sum.inr () : α ⊕ Unit)) = ![v ()] := by
    funext i; fin_cases i; rfl
  simp only [hv]
  constructor
  · rintro ⟨v,hv,hs⟩
    have he := standardOmegaFormula_unique R hR hExt hv hStd.1
    simpa only [he, modelReal] using hs
  · intro h
    exact ⟨fun _ => ω,hStd.1,h⟩

end TuringJump.Models
