module

public import TuringJump.Models.Cohen.ChoiceFunctions
public import TuringJump.Models.Cohen.LogicalHullAll
public import TuringJump.Models.Cohen.MembershipSyntax
public import TuringJump.Models.Cohen.ValuationGraphGround
public import TuringJump.Models.Ordinals.SurjectionCollapse

/-! Actual ordinal covers and valuation-name closure in one ground model,
together with all previously constructed forcing and ZF name operators. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder

def OrdinalGroundCover (M : ZFSet) : Prop :=
  ∀ B ∈ M, ∃ δ ∈ M, ∃ g ∈ M, δ.IsOrdinal ∧ IsSurjectionGraph δ B g

theorem ordinalGroundCover_of_hull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hOrdinal : ∀ B : S, SetUniverse.mk (ordinalCoverOrdinal B.val.value) ∈ S)
    (hGraph : ∀ B : S, SetUniverse.mk (ordinalCoverGraph B.val.value) ∈ S) :
    OrdinalGroundCover (transitiveModelSet e) := by
  intro B hB
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hB
  have hb : collapseElement e (e i) = B := by
    simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi
  let δ : S := ⟨⟨ordinalCoverOrdinal (e i).val.value⟩,hOrdinal (e i)⟩
  let g : S := ⟨⟨ordinalCoverGraph (e i).val.value⟩,hGraph (e i)⟩
  have h := collapseElement_actualOrdinalSurjection e δ (e i) g
    (ordinalCover_spec (e i).val.value).1 (ordinalCover_spec (e i).val.value).2
  rw [hb] at h
  exact ⟨collapseElement e δ,(mem_collapseRange _ _).mpr ⟨e.symm δ,rfl⟩,
    collapseElement e g,(mem_collapseRange _ _).mpr ⟨e.symm g,rfl⟩,h⟩


end TuringJump.Models.CodedCohen
