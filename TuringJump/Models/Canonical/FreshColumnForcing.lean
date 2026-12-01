module

import TuringJump.Models.IndexedCohen.SemanticTransport

public import TuringJump.Models.Canonical.CountingNativeColumn

/-! The actual chosen nice parameter is forcing-equal to the original name in
both the same expanded counting ground and its literal native indexed forcing.
No collapse commutation of the nice-name operator is assumed. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding

private theorem forcesEq_indexedCohenPreorderOfEq (I P : ZFSet)
    (hP : P = conditionSet I) (p : CodedCondition P) (sigma tau : ZFSet) :
    letI := indexedCohenPreorderOfEq I P hP
    ForcesEq p sigma tau ↔ ForcesEq (conditionEquivOfEq hP p) sigma tau := by
  subst P
  rfl

/-- Atomic equality preservation from the actual source expansion to the
canonical native indexed Cohen order. All names and the condition move. -/
theorem forcesEq_nativeIndexedCohen_moving_collapse
    (K : ZFSet) (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (sigma tau : expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) (conditionSet K)),
      let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
      ForcesEq p.val sigma.val.value tau.val.value ↔
        ForcesEq (movingIndexedCohenConditionOrderIso e hn I Ps rfl p)
          (collapseElement e sigma) (collapseElement e tau) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  intro T e hn hI hP hOS sigma tau p
  let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
  let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
  let O : expandedMembershipReduct T := ⟨⟨forcingOrderTable (P := conditionSet K)⟩,hOS⟩
  have h := (expansion_atomicForcing_moving_collapse
    (logicalClausePredicates (P := conditionSet K)) f T e Ps O rfl
    logicalClausePredicates_zero logicalClausePredicates_one sigma tau p).2
  rw [movingIndexedCohenConditionPreorder_eq e hn I Ps rfl] at h
  exact h.trans (forcesEq_indexedCohenPreorderOfEq (collapseElement e I) (collapseElement e Ps)
    (collapseElement_indexedCohenConditionSet e hn I Ps rfl)
    (movingConditionEquiv e Ps p) (collapseElement e sigma) (collapseElement e tau))


/-- The actually constructed chosen source nice parameter, as an actual native
name in the same model, remains forcing-equal to the original name at the exact
moved source condition. Every ordinary native generic through that condition
therefore gives equal values. The full selected column avoids its actual native
protected support. -/
theorem niceFreshColumn_native_forcing_and_eval
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure
      (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase))) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk (columnIndexSet realColumnBase) ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet (columnIndexSet realColumnBase)) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet (columnIndexSet realColumnBase))) ∈ expandedMembershipReduct T)
      (_hHull : SourceFreshColumnHullRealization (expandedMembershipReduct T))
      (A : ZFSet)
      (_hGround : let Ps : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
        letI := movingConditionPreorder e Ps
        FixedLogicalGroundProperties (P := collapseElement e Ps) (transitiveModelSet e) A)
      (p : HullCondition (expandedMembershipReduct T) (conditionSet (columnIndexSet realColumnBase)))
      (tau : expandedMembershipReduct T)
      (_hsub : SetForcing.Forces Set.univ
        (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
        ![tau.val.value,codedCheck (cohenTop (columnIndexSet realColumnBase)).val omega.value] p.val),
      letI := realColumnBase_uncountable
      let I : expandedMembershipReduct T := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
      let Ps : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
      let alpha := niceFreshColumn realColumnBase p.val tau.val.value
      let pc := movingIndexedCohenConditionOrderIso e hn I Ps rfl p
      ∃ hNu : SetUniverse.mk (niceColumnParameter realColumnBase p.val tau.val.value) ∈ expandedMembershipReduct T,
      ∃ hj : ∀ n, SetUniverse.mk (columnEmbedding realColumnBase alpha n).val ∈ expandedMembershipReduct T,
        let nu : expandedMembershipReduct T := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
        let jc := collapsedColumnEmbedding e I (columnEmbedding realColumnBase alpha) hj
        collapseElement e nu ∈ transitiveModelSet e ∧
        columnIndexFunctionGraph jc ∈ transitiveModelSet e ∧
        columnName jc ∈ transitiveModelSet e ∧
        ForcesEq pc (collapseElement e tau) (collapseElement e nu) ∧
        (∀ n, jc n ∉ protectedSupport (collapseElement e nu)
          (⊤ : Condition (collapseElement e I)) ((orderEquiv (collapseElement e I)).symm pc)) ∧
        ∀ F : Order.PFilter (CodedCondition (conditionSet (collapseElement e I))),
          pc ∈ F →
          (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e I)) D →
            ∃ q ∈ F, q.val ∈ D) →
          codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e I)) F} (collapseElement e tau) =
            codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e I)) F} (collapseElement e nu) := by
  let := membershipExpansionStructure
    (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase))) f
  intro T e hn hw hI hP hOS hHull A hGround p tau hsub
  let := realColumnBase_uncountable
  let I : expandedMembershipReduct T := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
  let Ps : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
  let alpha := niceFreshColumn realColumnBase p.val tau.val.value
  let pc := movingIndexedCohenConditionOrderIso e hn I Ps rfl p
  obtain ⟨hNu,hj,hNuM,hGraphM,hNameM,hFresh⟩ :=
    nativeFreshColumn_of_canonical_ground e hn hw hI hP hHull A hGround p tau hsub
  let nu : expandedMembershipReduct T := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
  have hSourceEq : ForcesEq p.val tau.val.value nu.val.value := (hHull p tau hsub).2.2.2.2.1
  have hNativeEq : ForcesEq pc (collapseElement e tau) (collapseElement e nu) :=
    (forcesEq_nativeIndexedCohen_moving_collapse (columnIndexSet realColumnBase) f
      T e hn hI hP hOS tau nu p).mp hSourceEq
  have hGN : FixedLogicalGroundProperties (P := conditionSet (collapseElement e I))
      (transitiveModelSet e) A := by
    have h := hGround
    change @FixedLogicalGroundProperties (collapseElement e Ps) (movingConditionPreorder e Ps)
      (transitiveModelSet e) A at h
    rw [movingIndexedCohenConditionPreorder_eq e hn I Ps rfl] at h
    exact (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq
      (collapseElement e I) (collapseElement e Ps)
      (collapseElement_indexedCohenConditionSet e hn I Ps rfl) _ _).mp h
  refine ⟨hNu,hj,hNuM,hGraphM,hNameM,hNativeEq,hFresh,?_⟩
  intro F hpF hg
  obtain ⟨_,hMt,_,_,_,_,_,_,_,_,hD,hW,hLD,hLW⟩ := hGN
  have hAtomic := (logical_truth_of_model_generic (transitiveModelSet e) hMt hD hW hLD hLW F hg).1
  have hTauM : collapseElement e tau ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm tau,rfl⟩
  exact ((hAtomic _ hTauM _ hNuM).2).mp ⟨pc,hpF,hNativeEq⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
