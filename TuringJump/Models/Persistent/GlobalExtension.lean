module

import TuringJump.Models.Moving.CollapseProductGround
import TuringJump.Models.Moving.GlobalExtensionReflection
import TuringJump.Models.Moving.PersistentExtension
import TuringJump.Models.Moving.GlobalExtensionWitness
public import TuringJump.Coding.Persistent.Automorphism
public import TuringJump.Degrees.Jump

/-! Source 4.4.3: an actual global extension of the original persistent map.
The negative assertion is reflected; the same external persistent extension
enters both counting extensions, and its bounded graph descends. -/

@[expose] public section
namespace TuringJump.ClassicalDegree
open FirstOrder Models Models.SetForcing

/-- Every original persistent automorphism of a countable ideal containing
zero-jump extends, on every original input, to an actual global degree
order automorphism. No forcing/model/global-existence premise is supplied. -/
theorem Persistent.exists_global_extension
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hp : Persistent rho) (hz : jump ⊥ ∈ I) :
    ∃ pi : ClassicalDegree ≃o ClassicalDegree, ∀ a : I, pi a.val = (rho a).val := by
  classical
  by_contra hno
  obtain ⟨A,hAc,hAt,_hTheoryA,_hArA,hGraph⟩ :=
    exists_persistentGraph_container hI rho hp hz
  obtain ⟨S,e,D,hD,hOld,_hParams,hn,hw,hAr,hProps,hDiagram⟩ :=
    CodedCollapse.exists_reflected_product_diagram SetDegreeObjects.allDegreeObjects A hAc hAt
      ∅ Set.countable_empty
  have hcopy := hProps
  obtain ⟨hc,ht,hTheory,_hAM,hAMsub,_hw,_hn,hPM,_rest⟩ := hcopy
  obtain ⟨hIJ,sigma,hPersistent,hExt⟩ :=
    exists_moved_persistent_extension e hn hw hAr I hI rho hp hz A hGraph hAMsub
  let K := collapseElement e D
  let P := CodedCollapse.collapseConditionSet K
  obtain ⟨F,_hpF,hGeneric⟩ := exists_countable_model_generic (transitiveModelSet e)
    (ZFSet.prod P P) hc (productCondition (CodedCollapse.wordEquiv K [])
      (CodedCollapse.wordEquiv K []))
  obtain ⟨hFullL,hFullR,hIntersection⟩ := hDiagram F hGeneric
  have hGenL := leftFilter_model_generic ht hTheory hPM F hGeneric
  have hGenR := rightFilter_model_generic ht hTheory hPM F hGeneric
  obtain ⟨hBound,hLeft,hRight⟩ := movedDegreeMapGraph_mem_both e hn hw D hD hAr
    sigma hPersistent A hProps (leftFilter F) (rightFilter F) hGenL hGenR hFullL hFullR
  have hKM : K ∈ transitiveModelSet e := (collapseElementEquiv e D).property
  have hBoundM : ZFSet.prod K K ∈ transitiveModelSet e :=
    transitiveModel_prod_mem ht hTheory hKM hKM
  have hDescended := hIntersection _ (ZFSet.prod K K) hBoundM hBound hLeft hRight
  have hPositive := moved_globalExtensionFormula_of_canonicalGraphs e hn hw hAr D hD
    hI rho (hAMsub hGraph) hIJ sigma hExt hDescended
  obtain ⟨hmem,hNegative⟩ := GlobalDegreeExtension.not_globalExtensionFormula_moving
    hI rho hno e hAt hOld hGraph D hD
  exact hNegative hPositive

end TuringJump.ClassicalDegree
