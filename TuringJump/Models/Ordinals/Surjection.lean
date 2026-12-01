module

public import Mathlib.SetTheory.ZFC.Ordinal

/-! Actual small ordinal covers of arbitrary ambient sets. The well-order used
here is chosen on the small type of elements, with no hypothesis on the set. -/

@[expose] public section
namespace TuringJump.Models

universe u

/-- A total single-valued graph onto `B`, containing exactly ordered pairs
with the stated domain and codomain. -/
def IsSurjectionGraph (δ B g : ZFSet.{u}) : Prop :=
  (∀ p ∈ g, ∃ x ∈ δ, ∃ y ∈ B, p = ZFSet.pair x y) ∧
  (∀ x ∈ δ, ∃! y, y ∈ B ∧ ZFSet.pair x y ∈ g) ∧
  (∀ y ∈ B, ∃ x ∈ δ, ZFSet.pair x y ∈ g)

private abbrev CoverIndex (B : ZFSet.{u}) := Shrink.{u} B

private noncomputable def coverElement (B : ZFSet.{u}) (i : CoverIndex B) : B :=
  (equivShrink B).symm i

private noncomputable def coverCode (B : ZFSet.{u}) (i : CoverIndex B) : ZFSet.{u} :=
  (Ordinal.typein WellOrderingRel i).toZFSet

/-- A small von Neumann ordinal covering the original set. -/
noncomputable def ordinalCoverOrdinal (B : ZFSet.{u}) : ZFSet.{u} :=
  (Ordinal.type (@WellOrderingRel (Shrink.{u} B))).toZFSet

/-- The actual set of pairs enumerating the original set. -/
noncomputable def ordinalCoverGraph (B : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Shrink.{u} B =>
    ZFSet.pair (Ordinal.typein WellOrderingRel i).toZFSet ((equivShrink B).symm i).val

private theorem coverCode_mem (B : ZFSet.{u}) (i : CoverIndex B) :
    coverCode B i ∈ ordinalCoverOrdinal B :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.typein_lt_type _ _)

private theorem coverCode_injective (B : ZFSet.{u}) : Function.Injective (coverCode B) := by
  intro i j h
  exact Ordinal.typein_injective WellOrderingRel (Ordinal.toZFSet_injective h)

private theorem coverCode_surjective (B : ZFSet.{u}) {x : ZFSet.{u}}
    (hx : x ∈ ordinalCoverOrdinal B) : ∃ i, coverCode B i = x := by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨i, hi⟩ := Ordinal.typein_surj WellOrderingRel ho
  exact ⟨i, congrArg Ordinal.toZFSet hi⟩

private theorem mem_coverGraph (B : ZFSet.{u}) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ ordinalCoverGraph B ↔
      ∃ i, coverCode B i = x ∧ (coverElement B i).val = y := by
  simp only [ordinalCoverGraph, ZFSet.mem_range, ZFSet.pair_inj, coverCode, coverElement]

/-- The concrete chosen operators satisfy the full graph specification. -/
theorem ordinalCover_spec (B : ZFSet.{u}) :
    (ordinalCoverOrdinal B).IsOrdinal ∧
      IsSurjectionGraph (ordinalCoverOrdinal B) B (ordinalCoverGraph B) := by
  refine ⟨ZFSet.isOrdinal_toZFSet _, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨_, coverCode_mem B i, _, (coverElement B i).property, rfl⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := coverCode_surjective B hx
    refine ⟨(coverElement B i).val, ⟨(coverElement B i).property,
      (mem_coverGraph B _ _).mpr ⟨i, rfl, rfl⟩⟩, ?_⟩
    intro y hy
    obtain ⟨j, hj, h'y⟩ := (mem_coverGraph B _ _).mp hy.2
    have hji := coverCode_injective B hj
    subst j
    exact h'y.symm
  · intro y hy
    let i : CoverIndex B := equivShrink B ⟨y, hy⟩
    have hi : (coverElement B i).val = y := by
      exact congrArg Subtype.val ((equivShrink B).symm_apply_apply ⟨y, hy⟩)
    exact ⟨coverCode B i, coverCode_mem B i,
      (mem_coverGraph B _ _).mpr ⟨i, rfl, hi⟩⟩


end TuringJump.Models
