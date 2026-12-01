module

public import TuringJump.Models.Forcing.ValuationRank
public import TuringJump.Models.Ordinals.CollapseSegments
public import TuringJump.Models.Elementary.ExpandedHull

/-! Rank bounds from actual rank-operator closure of an elementary hull. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded

noncomputable def rankName (a _b : ZFSet) : ZFSet := a.rank.toZFSet

/-- The extra countable family leaves every supplied operator available. -/
noncomputable def rankOperators (f : ℕ → ZFSet → ZFSet → ZFSet) :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0 => rankName
  | n + 1 => f n

/-- An inequality: collapse does not commute with the rank operation in general. -/
theorem collapseElement_rank_le
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hr : ∀ X : S, SetUniverse.mk X.val.value.rank.toZFSet ∈ S)
    (X O : S) (hO : O.val.value = X.val.value.rank.toZFSet) :
    (collapseElement e X).rank ≤ (collapseElement e O).rank := by
  have main : ∀ a : ZFSet, ∀ X O : S, X.val.value = a →
      O.val.value = a.rank.toZFSet →
      (collapseElement e X).rank ≤ (collapseElement e O).rank := by
    intro a
    induction a using ZFSet.inductionOn with
    | h a ih =>
      intro X O hX hO
      apply ZFSet.rank_le_iff.mpr
      intro z hz
      obtain ⟨Y, hY, rfl⟩ := (mem_collapseElement e X z).mp hz
      let R : S := ⟨⟨Y.val.value.rank.toZFSet⟩, hr Y⟩
      have hb := ih Y.val.value (hX ▸ hY) Y R rfl rfl
      have hm : R.val.value ∈ O.val.value := by
        rw [hO]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (ZFSet.rank_lt_of_mem (hX ▸ hY))
      exact hb.trans_lt (ZFSet.rank_lt_of_mem ((collapseElement_mem_iff e R O).mpr hm))
  exact main X.val.value X O rfl hO

/-- Every collapsed set has an actual ordinal bound belonging to the old model. -/
theorem transitiveModelSet_old_rank_bounds
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hr : ∀ X : S, SetUniverse.mk X.val.value.rank.toZFSet ∈ S) :
    ∀ σ ∈ transitiveModelSet e, ∃ θ : Ordinal,
      θ.toZFSet ∈ transitiveModelSet e ∧ σ.rank ≤ θ := by
  intro σ hσ
  obtain ⟨i, hi⟩ := (mem_collapseRange _ _).mp hσ
  let X := e i
  have hx : collapseElement e X = σ := by
    simpa only [X, collapseElement, e.symm_apply_apply, modelCollapse] using hi
  let O : S := ⟨⟨X.val.value.rank.toZFSet⟩, hr X⟩
  refine ⟨(collapseElement e O).rank, ?_, ?_⟩
  · rw [collapseElement_toZFSet_rank e O (ZFSet.isOrdinal_toZFSet _)]
    exact (mem_collapseRange _ _).mpr ⟨e.symm O, rfl⟩
  · rw [← hx]
    exact collapseElement_rank_le e hr X O rfl

theorem ordinal_mem_moving_ground
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hr : ∀ X : S, SetUniverse.mk X.val.value.rank.toZFSet ∈ S)
    (G : Set ZFSet) {x : ZFSet}
    (hx : x ∈ codedExtension (transitiveModelSet e) G) (ho : x.IsOrdinal) :
    x ∈ transitiveModelSet e :=
  ordinal_mem_ground_of_rank_bounds (transitiveModelSet_transitive e)
    (transitiveModelSet_old_rank_bounds e hr) G hx ho


end TuringJump.Models
