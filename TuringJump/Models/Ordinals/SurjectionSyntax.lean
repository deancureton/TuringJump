module

public import TuringJump.Models.Ordinals.Surjection
public import TuringJump.Coding.Membership.TransitiveWellFoundedSyntax

/-! Finite literal membership syntax for the actual ordinal cover operators. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Slots are domain, codomain and graph. All quantifiers are literal finite syntax. -/
def surjectionGraphB : membershipLanguage.BoundedFormula Empty 3 :=
  (((memB 3 2).imp
    ((memB 4 0 ⊓ ((memB 5 1 ⊓ pairGraphB 4 5 3).ex)).ex)).all) ⊓
  ((((memB 3 0).imp
    ((memB 4 1 ⊓ selectionB 2 3 4 ⊓
      ((memB 5 1 ⊓ selectionB 2 3 5).imp (eqB 5 4)).all).ex)).all) ⊓
  (((memB 3 1).imp ((memB 4 0 ⊓ selectionB 2 4 3).ex)).all))

/-- Arbitrary labels for the three original objects. -/
def surjectionGraphFormula {α : Type} (δ B g : α) : membershipLanguage.Formula α :=
  surjectionGraphB.toFormula.relabel (Sum.elim Empty.elim ![δ,B,g])

theorem realize_surjectionGraphB (v : Fin 3 → SetUniverse) (u : Empty → SetUniverse) :
    surjectionGraphB.Realize u v ↔
      IsSurjectionGraph (v 0).value (v 1).value (v 2).value := by
  simp only [surjectionGraphB, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, memB_realize, pairGraphB_realize,
    selectionB_realize, eqB_realize]
  constructor
  · rintro ⟨hn, ht, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, he⟩ := hn ⟨p⟩ hp
      exact ⟨x.value, hx, y.value, hy, he⟩
    · intro x hx
      obtain ⟨y, ⟨hy, hg⟩, hu⟩ := ht ⟨x⟩ hx
      exact ⟨y.value, ⟨hy, hg⟩, fun z hz => congrArg SetUniverse.value (hu ⟨z⟩ hz)⟩
    · intro y hy
      obtain ⟨x, hx, hg⟩ := hs ⟨y⟩ hy
      exact ⟨x.value, hx, hg⟩
  · rintro ⟨hn, ht, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, he⟩ := hn p.value hp
      exact ⟨⟨x⟩, hx, ⟨y⟩, hy, he⟩
    · intro x hx
      obtain ⟨y, hy, hu⟩ := ht x.value hx
      exact ⟨⟨y⟩, ⟨hy.1, hy.2⟩, fun z hz => SetUniverse.ext (hu z.value hz)⟩
    · intro y hy
      obtain ⟨x, hx, hg⟩ := hs y.value hy
      exact ⟨⟨x⟩, hx, hg⟩

theorem realize_surjectionGraphFormula {α : Type} (δ B g : α) (v : α → SetUniverse) :
    (surjectionGraphFormula δ B g).Realize v ↔
      IsSurjectionGraph (v δ).value (v B).value (v g).value := by
  rw [surjectionGraphFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact realize_surjectionGraphB _ _

/-- Ordinalhood and the exact surjective function graph, in pure membership syntax. -/
noncomputable def ordinalSurjectionFormula {α : Type} (δ B g : α) :
    membershipLanguage.Formula α :=
  Coding.TransitiveWellFounded.ordinalFormula δ ⊓ surjectionGraphFormula δ B g

private theorem realize_ordinalFormula {α : Type} (δ : α) (v : α → SetUniverse) :
    (Coding.TransitiveWellFounded.ordinalFormula δ).Realize v ↔ (v δ).value.IsOrdinal := by
  rw [Coding.TransitiveWellFounded.ordinalFormula_semantics
    (fun x y : SetUniverse => x.value ∈ y.value) (fun _ => Iff.rfl)]
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  constructor
  · rintro ⟨h, ht⟩
    exact ⟨fun x hx y hy => h ⟨x⟩ hx ⟨y⟩ hy,
      fun x hx y hy z hz => ht ⟨x⟩ hx ⟨y⟩ hy ⟨z⟩ hz⟩
  · rintro ⟨h, ht⟩
    exact ⟨fun x hx y hy => h _ hx hy,
      fun x hx y hy z hz => ht _ hx _ hy hz⟩

/-- Exact ambient semantics. No enumeration or ordinal hypothesis is added. -/
theorem realize_ordinalSurjectionFormula {α : Type} (δ B g : α) (v : α → SetUniverse) :
    (ordinalSurjectionFormula δ B g).Realize v ↔
      (v δ).value.IsOrdinal ∧ IsSurjectionGraph (v δ).value (v B).value (v g).value := by
  simp only [ordinalSurjectionFormula, Formula.realize_inf,
    realize_ordinalFormula, realize_surjectionGraphFormula]


end TuringJump.Models
