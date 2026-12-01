module

public import TuringJump.Coding.Abstract.DefinableGraphs
public import TuringJump.Models.Membership.TransitiveClosure

/-! Literal membership formulas for ordinals and well-founded coded relations.
The well-founded formula quantifies over subsets available in the interpreting
structure. Its semantics does not assert upward absoluteness. -/

@[expose] public section
namespace TuringJump.Coding.TransitiveWellFounded
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractMembershipPairs AbstractDefinableGraphs

variable {α : Type}

/-- Transitivity, with both membership quantifiers bounded by the set. -/
noncomputable def transitiveFormula (a : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr (0 : Fin 2)) (Sum.inl a)).imp
    ((memFormula (Sum.inr 1) (Sum.inr 0)).imp
      (memFormula (Sum.inr 1) (Sum.inl a)))).iAlls (Fin 2)

/-- A transitive set of transitive sets, equivalent to a von Neumann ordinal. -/
noncomputable def ordinalFormula (a : α) : membershipLanguage.Formula α :=
  transitiveFormula a ⊓
    ((memFormula (Sum.inr ()) (Sum.inl a)).imp
      (transitiveFormula (Sum.inr ()))).iAlls Unit


section Abstract
variable {D : Type*} [membershipLanguage.Structure D] (R : D → D → Prop)
variable (hR : ∀ b : Fin 2 → D,
  Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))

include hR

private theorem mem_semantics (x y : α) (v : α → D) :
    (memFormula x y).Realize v ↔ R (v x) (v y) := by
  exact hR _

include hR


theorem transitiveFormula_semantics (a : α) (v : α → D) :
    (transitiveFormula a).Realize v ↔
      ∀ x, R x (v a) → ∀ y, R y x → R y (v a) := by
  simp only [transitiveFormula, Formula.realize_iAlls, Formula.realize_imp,
    mem_semantics R hR, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h x hx y hy => h ![x,y] hx hy,
    fun h b hx hy => h (b 0) hx (b 1) hy⟩

theorem ordinalFormula_semantics (a : α) (v : α → D) :
    (ordinalFormula a).Realize v ↔
      (∀ x, R x (v a) → ∀ y, R y x → R y (v a)) ∧
      ∀ x, R x (v a) → ∀ y, R y x → ∀ z, R z y → R z x := by
  simp only [ordinalFormula, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, mem_semantics R hR, transitiveFormula_semantics R hR,
    Sum.elim_inl, Sum.elim_inr]
  exact and_congr_right (fun _ =>
    ⟨fun h x hx => h (fun _ => x) hx, fun h b hb => h (b ()) hb⟩)


end Abstract
end TuringJump.Coding.TransitiveWellFounded
