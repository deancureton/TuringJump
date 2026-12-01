module

import TuringJump.Models.IndexedCohen.SemanticTransport

public import TuringJump.Models.Canonical.FreshColumnForcing
public import TuringJump.Models.IndexedCohen.NiceShapeCollapse

/-! Actual normalization of an arbitrary retained name whose value is a real,
inside the same canonical counting hull and ordinary native generic. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding

private theorem forces_indexedCohenPreorderOfEq (I P : ZFSet)
    (hP : P = conditionSet I) (S : Set ZFSet) {n : ℕ}
    (phi : CodedCohen.Formula n) (v : Fin n → ZFSet) (p : CodedCondition P) :
    letI := indexedCohenPreorderOfEq I P hP
    Forces S phi v p ↔ Forces S phi v (conditionEquivOfEq hP p) := by
  subst P
  rfl

/-- Full logical forcing, including all negative and name quantifiers, moves
from the actual source hull to its literal native indexed Cohen order. -/
theorem logicalForcing_nativeIndexedCohen_moving_collapse
    (K : ZFSet) (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      {n : ℕ} (phi : CodedCohen.Formula n) (v : Fin n → expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) (conditionSet K)),
      let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
      Forces Set.univ phi (fun i => (v i).val.value) p.val ↔
        Forces {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
          (movingIndexedCohenConditionOrderIso e hn I Ps rfl p) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  intro T e hn hI hP hOS n phi v p
  let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
  let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
  have h := logicalForcing_moving_collapse f hfPair T e hn hP hOS phi v p
  dsimp only at h
  rw [movingIndexedCohenConditionPreorder_eq e hn I Ps rfl] at h
  exact h.trans (forces_indexedCohenPreorderOfEq (collapseElement e I) (collapseElement e Ps)
    (collapseElement_indexedCohenConditionSet e hn I Ps rfl)
    {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
    (movingConditionEquiv e Ps p))


private theorem cohenTop_value (I : ZFSet) :
    (cohenTop I).val = (finiteOrdinal 0).value := by
  change code (⊤ : Condition I) = (finiteOrdinal 0).value
  rw [finiteOrdinal_zero_value]
  ext z
  simp only [mem_code,Condition.graph_top,Finset.notMem_empty,false_and,exists_false,ZFSet.notMem_empty]

/-- Source forcing of realness is obtained from actual native real value and
ordinary generic truth. The returned source condition is pulled back from a
native condition in the same filter and is stronger than the original anchor.
Checking closure and omega transport are actual canonical-function consequences. -/
theorem exists_source_real_forcing_of_canonical_native_eval
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K))
      (candidateTripleGroundFunctions p0 extra)
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (A : ZFSet)
      (_hGround : let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
        letI := movingConditionPreorder e Ps
        FixedLogicalGroundProperties (P := collapseElement e Ps) (transitiveModelSet e) A)
      (r : HullCondition (expandedMembershipReduct T) (conditionSet K))
      (tau : expandedMembershipReduct T),
      ∀ (F : Order.PFilter (CodedCondition (conditionSet (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))))),
        movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩ ⟨⟨conditionSet K⟩,hP⟩ rfl r ∈ F →
        (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))) D →
          ∃ q ∈ F, q.val ∈ D) →
        codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))) F}
          (collapseElement e tau) ⊆ omega.value →
        ∃ p : HullCondition (expandedMembershipReduct T) (conditionSet K),
          movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩ ⟨⟨conditionSet K⟩,hP⟩ rfl p ∈ F ∧ p ≤ r ∧
          Forces Set.univ
            (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
            ![tau.val.value,codedCheck (cohenTop K).val omega.value] p.val := by
  let f := candidateTripleGroundFunctions p0 extra
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS A hGround r tau F hrF hg hReal
  let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
  let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
  let L := movingIndexedCohenConditionOrderIso e hn I Ps rfl
  let M := transitiveModelSet e
  let G : Set ZFSet := {q | q ∈ genericFilterSet (conditionSet (collapseElement e I)) F}
  have hGN : FixedLogicalGroundProperties (P := conditionSet (collapseElement e I)) M A := by
    have h := hGround
    change @FixedLogicalGroundProperties (collapseElement e Ps) (movingConditionPreorder e Ps) M A at h
    rw [movingIndexedCohenConditionPreorder_eq e hn I Ps rfl] at h
    exact (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq (collapseElement e I) (collapseElement e Ps)
      (collapseElement_indexedCohenConditionSet e hn I Ps rfl) M A).mp h
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 extra T
  have hTop : SetUniverse.mk (cohenTop K).val ∈ expandedMembershipReduct T := by
    simpa only [cohenTop_value] using hn 0
  let top : HullCondition (expandedMembershipReduct T) (conditionSet K) := ⟨cohenTop K,hTop⟩
  let C : expandedMembershipReduct T :=
    ⟨⟨codedCheck (cohenTop K).val omega.value⟩,hcheck (hullConditionElement top) ⟨omega,hw⟩⟩
  have hNativeTop : L top = cohenTop (collapseElement e I) := by
    apply CodedCondition.ext
    rw [movingIndexedCohenConditionOrderIso_val,cohenTop_value]
    have he : hullConditionElement top = (⟨finiteOrdinal 0,hn 0⟩ : expandedMembershipReduct T) :=
      Subtype.ext (SetUniverse.ext (cohenTop_value K))
    rw [he,collapseElement_numeral e hn 0]
  have hC : collapseElement e C = codedCheck (cohenTop (collapseElement e I)).val omega.value := by
    have hh := collapseElement_check e hcheck huncheck (hullConditionElement top) ⟨omega,hw⟩
    rw [collapseElement_omega e hn hw] at hh
    change collapseElement e C = codedCheck (L top).val omega.value at hh
    exact hNativeTop ▸ hh
  have htF : cohenTop (collapseElement e I) ∈ F :=
    Order.PFilter.mem_of_le (le_cohenTop _ (L r)) hrF
  have htG : (cohenTop (collapseElement e I)).val ∈ G :=
    (mem_genericFilterSet _ F _).mpr ⟨_,htF,rfl⟩
  have hEvalC : codedNameEval G (collapseElement e C) = omega.value := by
    rw [hC,codedNameEval_codedCheck G _ htG]
  have hLogical : LogicalTruth M F := by
    obtain ⟨_,hMt,_,_,_,_,_,_,_,_,hD,hW,hLD,hLW⟩ := hGN
    exact (logical_truth_of_model_generic M hMt hD hW hLD hLW F hg).2
  let phi := CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc)
  let v : Fin 2 → expandedMembershipReduct T := ![tau,C]
  have hRealize : phi.Realize (codedExtension M G)
      (fun i => codedNameEval G (collapseElement e (v i))) := by
    rw [CodedCohen.realize_boundedAll]
    intro x _ hx
    change x ∈ codedNameEval G (collapseElement e C)
    rw [hEvalC]
    exact hReal hx
  have hv (i : Fin 2) : collapseElement e (v i) ∈ M :=
    (mem_collapseRange _ _).mpr ⟨e.symm (v i),rfl⟩
  obtain ⟨q,hqF,hqForce⟩ := (hLogical phi (fun i => collapseElement e (v i)) hv).mpr hRealize
  obtain ⟨s,hsF,hsq,hsr⟩ := F.directed q hqF (L r) hrF
  let p := L.symm s
  refine ⟨p,?_,?_,?_⟩
  · change L (L.symm s) ∈ F
    rw [OrderIso.apply_symm_apply]
    exact hsF
  · change L.symm s ≤ r
    simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hsr
  · have hNative := forces_mono {x | x ∈ M} phi (fun i => collapseElement e (v i)) hsq hqForce
    have hp := (logicalForcing_nativeIndexedCohen_moving_collapse K f
      (candidateTripleGroundFunctions_pair p0 extra) T e hn hI hP hOS phi v p).mpr
      (by
        change Forces {x | x ∈ M} phi (fun i => collapseElement e (v i)) (L (L.symm s))
        simpa only [OrderIso.apply_symm_apply] using hNative)
    have he : (fun i => (v i).val.value) =
        ![tau.val.value,codedCheck (cohenTop K).val omega.value] := by
      funext i
      fin_cases i <;> rfl
    exact he ▸ hp

/-- Normalize any retained name having an actual real value in the same native
extension. Source realness forcing, the selected source nice name, its actual
native nice shape, equal value, and whole fresh native column are conclusions.
No ambient nice-operator commutation or native uncountability is assumed. -/
theorem exists_nice_fresh_normalization_of_canonical_native_real
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure
      (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
      (candidateTripleGroundFunctions p0 extra)
    letI := realColumnBase_uncountable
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
      (r : HullCondition (expandedMembershipReduct T) (conditionSet (columnIndexSet realColumnBase)))
      (tau : expandedMembershipReduct T),
      ∀ (F : Order.PFilter (CodedCondition (conditionSet
        (collapseElement e (⟨⟨columnIndexSet realColumnBase⟩,hI⟩ : expandedMembershipReduct T))))),
        movingIndexedCohenConditionOrderIso e hn ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
          ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩ rfl r ∈ F →
        (∀ D ∈ transitiveModelSet e, CodedDense
            (conditionSet (collapseElement e (⟨⟨columnIndexSet realColumnBase⟩,hI⟩ : expandedMembershipReduct T))) D →
          ∃ q ∈ F, q.val ∈ D) →
        codedNameEval {q | q ∈ genericFilterSet
            (conditionSet (collapseElement e (⟨⟨columnIndexSet realColumnBase⟩,hI⟩ : expandedMembershipReduct T))) F}
          (collapseElement e tau) ⊆ omega.value →
        ∃ p : HullCondition (expandedMembershipReduct T) (conditionSet (columnIndexSet realColumnBase)),
          p ≤ r ∧
          movingIndexedCohenConditionOrderIso e hn ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
            ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩ rfl p ∈ F ∧
          Forces Set.univ
            (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
            ![tau.val.value,codedCheck (cohenTop (columnIndexSet realColumnBase)).val omega.value] p.val ∧
          ∃ hNu : SetUniverse.mk (niceColumnParameter realColumnBase p.val tau.val.value) ∈ expandedMembershipReduct T,
          ∃ hj : ∀ n, SetUniverse.mk
              (columnEmbedding realColumnBase (niceFreshColumn realColumnBase p.val tau.val.value) n).val ∈ expandedMembershipReduct T,
            let I : expandedMembershipReduct T := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
            let Ps : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
            let nu : expandedMembershipReduct T := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
            let jc := collapsedColumnEmbedding e I
              (columnEmbedding realColumnBase (niceFreshColumn realColumnBase p.val tau.val.value)) hj
            HasNiceShape (⊤ : Condition (collapseElement e I)) (collapseElement e nu) ∧
            collapseElement e nu ∈ transitiveModelSet e ∧
            columnIndexFunctionGraph jc ∈ transitiveModelSet e ∧ columnName jc ∈ transitiveModelSet e ∧
            ForcesEq (movingIndexedCohenConditionOrderIso e hn I Ps rfl p)
              (collapseElement e tau) (collapseElement e nu) ∧
            (∀ n, jc n ∉ protectedSupport (collapseElement e nu)
              (⊤ : Condition (collapseElement e I))
              ((orderEquiv (collapseElement e I)).symm (movingIndexedCohenConditionOrderIso e hn I Ps rfl p))) ∧
            codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e I)) F}
              (collapseElement e tau) =
            codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e I)) F}
              (collapseElement e nu) := by
  let f := candidateTripleGroundFunctions p0 extra
  let := membershipExpansionStructure
    (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase))) f
  let := realColumnBase_uncountable
  dsimp only
  intro T e hn hw hI hP hOS hHull A hGround r tau F hrF hg hReal
  obtain ⟨p,hpF,hpr,hsub⟩ := exists_source_real_forcing_of_canonical_native_eval
    (columnIndexSet realColumnBase) p0 extra T e hn hw hI hP hOS A hGround r tau F hrF hg hReal
  obtain ⟨hNu,hj,hNuM,hGraphM,hNameM,hEq,hFresh,hEval⟩ :=
    niceFreshColumn_native_forcing_and_eval f T e hn hw hI hP hOS hHull A hGround p tau hsub
  have hShape := niceRealName_canonicalCounting_collapse (columnIndexSet realColumnBase)
    p0 extra T e hn hI p.val tau.val.value hNu
  exact ⟨p,hpr,hpF,hsub,hNu,hj,hShape,hNuM,hGraphM,hNameM,hEq,hFresh,hEval F hpF hg⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
