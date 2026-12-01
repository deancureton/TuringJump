module

public import TuringJump.Models.Satisfaction.DefinableSubsets
public import TuringJump.Coding.Membership.TransitiveWellFoundedRank

/-! The actual ordinal part of a transitive set is definable over that set.
No model axioms, countability, or choice principle for the interpreting set are
assumed: the finite ordinal predicate is absolute from transitivity alone. -/

@[expose] public section
namespace TuringJump.Models.OrdinalDefinability
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded

/-- All actual ordinals that belong to the original set. -/
noncomputable def ordinalPart (B : ZFSet) : ZFSet := B.sep ZFSet.IsOrdinal

@[simp] theorem mem_ordinalPart_iff (B x : ZFSet) :
    x ∈ ordinalPart B ↔ x ∈ B ∧ x.IsOrdinal := ZFSet.mem_sep


/-- A transitive set's ordinal part is itself an actual von Neumann ordinal. -/
theorem ordinalPart_isOrdinal {B : ZFSet} (hB : B.IsTransitive) :
    (ordinalPart B).IsOrdinal := by
  apply ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
  constructor
  · intro x hx y hy
    obtain ⟨hxB,hx⟩ := (mem_ordinalPart_iff B x).mp hx
    exact (mem_ordinalPart_iff B y).mpr ⟨hB x hxB hy,hx.mem hy⟩
  · intro x hx
    exact ((mem_ordinalPart_iff B x).mp hx).2

/-- One parameter-free finite formula defines the entire original ordinal part,
with every quantifier evaluated in the original membership structure. -/
theorem ordinalPart_eq_definableSubset {B : ZFSet} (hB : B.IsTransitive) :
    ordinalPart B = DefinableSubsets.definableSubset B
      (ordinalFormula (Sum.inr () : Fin 0 ⊕ Unit)) Fin.elim0 := by
  apply ZFSet.ext
  intro x
  simp only [mem_ordinalPart_iff,DefinableSubsets.definableSubset,ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,ho⟩
    refine ⟨hx,hx,?_⟩
    exact (ordinalFormula_absolute hB (Sum.inr ())
      (Sum.elim Fin.elim0 (fun _ => ⟨⟨x⟩,hx⟩))).mpr ho
  · rintro ⟨hx,hx',ho⟩
    exact ⟨hx,(ordinalFormula_absolute hB (Sum.inr ())
      (Sum.elim Fin.elim0 (fun _ => ⟨⟨x⟩,hx'⟩))).mp ho⟩

/-- The ordinal part is an actual member of Def(B), even when B is empty. -/
theorem ordinalPart_mem_defSubsets {B : ZFSet} (hB : B.IsTransitive) :
    ordinalPart B ∈ DefinableSubsets.defSubsets B := by
  apply (DefinableSubsets.mem_defSubsets_iff B _).mpr
  exact ⟨0,ordinalFormula (Sum.inr ()),Fin.elim0,
    (ordinalPart_eq_definableSubset hB).symm⟩

/-- Every ordinal subset of B lies below its actual ordinal part. -/
theorem subset_ordinalPart_of_isOrdinal {B x : ZFSet} (hx : x.IsOrdinal)
    (hsub : x ⊆ B) : x ⊆ ordinalPart B := by
  intro y hy
  exact (mem_ordinalPart_iff B y).mpr ⟨hsub hy,hx.mem hy⟩

/-- Every actual ordinal subset of a transitive B is a member of Def(B).
The equality case with B's ordinal part is included. -/
theorem isOrdinal_mem_defSubsets_of_subset {B x : ZFSet} (hB : B.IsTransitive)
    (hx : x.IsOrdinal) (hsub : x ⊆ B) : x ∈ DefinableSubsets.defSubsets B := by
  have hpart := ordinalPart_isOrdinal hB
  obtain he | hm := (hx.subset_iff_eq_or_mem hpart).mp
    (subset_ordinalPart_of_isOrdinal hx hsub)
  · exact he ▸ ordinalPart_mem_defSubsets hB
  · exact (DefinableSubsets.transitive_defSubsets hB)
      (ordinalPart B) (ordinalPart_mem_defSubsets hB) hm

/-- The same coverage statement for Mathlib's actual ordinal-to-set conversion. -/
theorem toZFSet_mem_defSubsets_of_subset {B : ZFSet} (hB : B.IsTransitive)
    (theta : Ordinal) (hsub : theta.toZFSet ⊆ B) :
    theta.toZFSet ∈ DefinableSubsets.defSubsets B :=
  isOrdinal_mem_defSubsets_of_subset hB (ZFSet.isOrdinal_toZFSet theta) hsub

end TuringJump.Models.OrdinalDefinability
