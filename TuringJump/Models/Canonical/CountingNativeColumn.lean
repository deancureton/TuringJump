module

public import TuringJump.Models.IndexedCohen.FreshColumnCollapse

/-! The native column consequence of the same canonical counting ground.
Actual ZF and condition-set retention come from its constructed ground
properties; native name membership and freshness are conclusions. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding

theorem nativeFreshColumn_of_canonical_ground
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S)
    (hI : SetUniverse.mk (columnIndexSet realColumnBase) ∈ S)
    (hP : SetUniverse.mk (conditionSet (columnIndexSet realColumnBase)) ∈ S)
    (hHull : SourceFreshColumnHullRealization S)
    (A : ZFSet)
    (hGround : let Ps : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
      letI := movingConditionPreorder e Ps
      FixedLogicalGroundProperties (P := collapseElement e Ps) (transitiveModelSet e) A)
    (p : HullCondition S (conditionSet (columnIndexSet realColumnBase))) (tau : S)
    (hsub : SetForcing.Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![tau.val.value,codedCheck (cohenTop (columnIndexSet realColumnBase)).val omega.value] p.val) :
    letI := realColumnBase_uncountable
    let I : S := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
    let Ps : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
    let alpha := niceFreshColumn realColumnBase p.val tau.val.value
    ∃ hNu : SetUniverse.mk (niceColumnParameter realColumnBase p.val tau.val.value) ∈ S,
    ∃ hj : ∀ n, SetUniverse.mk (columnEmbedding realColumnBase alpha n).val ∈ S,
      let nu : S := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
      let jc := collapsedColumnEmbedding e I (columnEmbedding realColumnBase alpha) hj
      collapseElement e nu ∈ transitiveModelSet e ∧
      columnIndexFunctionGraph jc ∈ transitiveModelSet e ∧
      columnName jc ∈ transitiveModelSet e ∧
      ∀ n, jc n ∉ protectedSupport (collapseElement e nu)
        (⊤ : Condition (collapseElement e I))
        ((orderEquiv (collapseElement e I)).symm
          (movingIndexedCohenConditionOrderIso e hn I Ps rfl p)) := by
  let := realColumnBase_uncountable
  let I : S := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
  let Ps : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
  let alpha := niceFreshColumn realColumnBase p.val tau.val.value
  obtain ⟨hNu,hj,hFresh⟩ := niceFreshColumn_nativeFresh_of_hull_realization
    e hn hI hP hHull p tau hsub
  let nu : S := ⟨⟨niceColumnParameter realColumnBase p.val tau.val.value⟩,hNu⟩
  let jc := collapsedColumnEmbedding e I (columnEmbedding realColumnBase alpha) hj
  obtain ⟨_,_,hMT,_,_,_,_,hPM,_⟩ := hGround
  have hZF := ((model_membershipTheory_iff_zf_choice (membershipSetStructure (transitiveModelSet e))).mp hMT).1
  have hNativeP : conditionSet (collapseElement e I) ∈ transitiveModelSet e := by
    rw [← collapseElement_indexedCohenConditionSet e hn I Ps rfl]
    exact hPM
  obtain ⟨_,_,hGraph,_,_,_,_⟩ := hHull p tau hsub
  let G : S := ⟨⟨columnIndexGraph realColumnBase alpha⟩,hGraph⟩
  have hG : G.val.value = columnIndexFunctionGraph (columnEmbedding realColumnBase alpha) := rfl
  have hGraphNative : columnIndexFunctionGraph jc ∈ transitiveModelSet e := by
    rw [← collapseElement_columnIndexFunctionGraph e I _ hj hn G hG]
    exact (mem_collapseRange _ _).mpr ⟨e.symm G,rfl⟩
  refine ⟨hNu,hj,?_,hGraphNative,?_,hFresh⟩
  · exact (mem_collapseRange _ _).mpr ⟨e.symm nu,rfl⟩
  · exact collapsedColumnName_mem_zf e I _ hj hn hw G hG hZF hNativeP

end TuringJump.Models.DefinabilityName.CanonicalCollapse
