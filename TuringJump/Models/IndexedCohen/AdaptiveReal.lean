module

public import TuringJump.Models.Cohen.WordPairGenericTransport
public import TuringJump.Models.Cohen.PairGenericLevels

/-! The real read from an indexed generic column, its name valuation,
and its agreement with the projected natural Cohen filter. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohenAdaptiveReal
open FirstOrder SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding
open WordPairCohenGroundEmbedding WordPairCohenGenericTransport
open AdaptiveInsertionCodedForcing AdaptiveInsertionFilterReals
open CohenInsertion CohenInsertion.AdaptiveResidual

attribute [local instance] pairPreorder natCohenPreorder

/-- The actual union real of an ordinary finite-natural-graph coded filter. -/
def rawNatReal (C : Order.PFilter (CodedCondition natCohenConditionSet)) : Set ℕ :=
  {n | ∃ p ∈ C, (natConditionOrderIso.symm p).Mem n true}


/-- The literal original indexed column union, with actual source conditions. -/
def indexedColumnReal {I : ZFSet.{0}} (j : ℕ → I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Set ℕ :=
  {n | ∃ p : Condition I, orderEquiv I p ∈ F ∧ p.Mem (j n) true}

theorem eval_columnName_eq_realSet_indexedColumnReal {I : ZFSet.{0}} (j : ℕ → I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I))))
      (columnName j) = realSet (indexedColumnReal j F) :=
  eval_columnName_codedPFilter j F

/-- The natural graph-filter projection has exactly the original indexed
column real. Both inclusions use the actual column forcing projection. -/
theorem rawNatReal_columnPFilter {I : ZFSet.{0}} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    rawNatReal (natCohenPFilter (columnPFilter j (originalConditionPFilter F))) =
      indexedColumnReal j F := by
  ext n
  constructor
  · rintro ⟨q,hq,hbit⟩
    have hr : natConditionOrderIso.symm q ∈ columnPFilter j (originalConditionPFilter F) := hq
    obtain ⟨p,hp,he⟩ := (mem_columnPFilter_iff j _ _).mp hr
    refine ⟨p,(mem_originalConditionPFilter F p).mp hp,?_⟩
    apply (mem_columnProjection j p n true).mp
    rw [he]
    exact hbit
  · rintro ⟨p,hp,hbit⟩
    have hp' : p ∈ originalConditionPFilter F := (mem_originalConditionPFilter F p).mpr hp
    have hc : columnProjection j p ∈ columnPFilter j (originalConditionPFilter F) :=
      (mem_columnPFilter_iff j _ _).mpr ⟨p,hp',rfl⟩
    refine ⟨natConditionOrderIso (columnProjection j p),
      (mem_natCohenPFilter _ _).mpr hc,?_⟩
    rw [OrderIso.symm_apply_apply]
    exact (mem_columnProjection j p n true).mpr hbit


end TuringJump.Models.IndexedCohenAdaptiveReal
