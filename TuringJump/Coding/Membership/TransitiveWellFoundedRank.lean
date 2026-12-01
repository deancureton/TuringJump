module

public import TuringJump.Coding.Membership.TransitiveWellFoundedSyntax

/-! Literal well-foundedness and recursive ordinal rankings in actual transitive
set models. Separation and replacement construct the internal recursive rank
graph from internal well-foundedness. Its actual set-valued ranks prove
well-foundedness absolute for original internal coded relations and domains. -/

@[expose] public section
namespace TuringJump.Coding.TransitiveWellFounded
open FirstOrder FirstOrder.Language TuringJump.Models
open AbstractMembershipPairs AbstractDefinableGraphs

abbrev ModelElement (M : ZFSet) := membershipSetStructure M

def modelMem {M : ZFSet} (x y : ModelElement M) : Prop := x.val.value ∈ y.val.value

private theorem modelRel {M : ZFSet} (b : Fin 2 → ModelElement M) :
    Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ modelMem (b 0) (b 1) :=
  Iff.rfl


/-- Bounded transitivity is absolute for an actual original transitive model. -/
theorem transitiveFormula_absolute {M : ZFSet} (hM : M.IsTransitive)
    (a : α) (v : α → ModelElement M) :
    (transitiveFormula a).Realize v ↔ (v a).val.value.IsTransitive := by
  rw [transitiveFormula_semantics modelMem modelRel]
  constructor
  · intro h x hx y hy
    exact h ⟨⟨x⟩,hM _ (v a).property hx⟩ hx
      ⟨⟨y⟩,hM _ (hM _ (v a).property hx) hy⟩ hy
  · intro h x hx y hy
    exact h _ hx hy

/-- Literal internal ordinal correctness follows from transitivity alone.
There is no added ordinal-correctness premise or assumed ordinal instance. -/
theorem ordinalFormula_absolute {M : ZFSet} (hM : M.IsTransitive)
    (a : α) (v : α → ModelElement M) :
    (ordinalFormula a).Realize v ↔ (v a).val.value.IsOrdinal := by
  simp only [ordinalFormula, Formula.realize_inf, Formula.realize_iAlls,
    Formula.realize_imp, transitiveFormula_absolute hM]
  change (v a).val.value.IsTransitive ∧
    (∀ b : Unit → ModelElement M, (b ()).val.value ∈ (v a).val.value →
      (b ()).val.value.IsTransitive) ↔ _
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  exact and_congr_right (fun _ =>
    ⟨fun h x hx => h (fun _ => ⟨⟨x⟩,hM _ (v a).property hx⟩) hx,
      fun h b hb => h _ hb⟩)

theorem unorderedPair_absolute {M : ZFSet} (hM : M.IsTransitive)
    (x y p : ModelElement M) :
    UnorderedPair modelMem x y p ↔ p.val.value = {x.val.value,y.val.value} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h ⟨⟨z⟩,hM _ p.property hz⟩).mp hz with hz | hz
      · exact Or.inl (congrArg (fun t => t.val.value) hz)
      · exact Or.inr (congrArg (fun t => t.val.value) hz)
    · rintro (rfl | rfl)
      · exact (h x).mpr (Or.inl rfl)
      · exact (h y).mpr (Or.inr rfl)
  · intro h z
    change z.val.value ∈ p.val.value ↔ z = x ∨ z = y
    rw [h,ZFSet.mem_pair]
    simp only [Subtype.ext_iff,SetUniverse.ext_iff]


end TuringJump.Coding.TransitiveWellFounded
