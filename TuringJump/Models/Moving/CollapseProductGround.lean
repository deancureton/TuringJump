module

public import TuringJump.Models.MovingForcing.CommonGround
public import TuringJump.Models.Moving.ProductGroundClosure
public import TuringJump.Models.Products.ProductBoundedIntersection
public import TuringJump.Models.SetForcing.ProductGeneric
public import TuringJump.Models.SetForcing.ProductOrderTable
public import TuringJump.Models.Moving.CollapseProductTransport
public import TuringJump.Models.SetForcing.CodePreservingDiagram

/-! Actual shared moving collapse/product diagram for reflection. -/

@[expose] public section
namespace TuringJump.Models.CodedCollapse
open FirstOrder SetForcing

noncomputable abbrev reflectedProductPosets (D : ZFSet) : Fin 3 → ZFSet :=
  Fin.cases (collapseConditionSet D) (Fin.cases (collapseConditionSet D)
    (Fin.cases (ZFSet.prod (collapseConditionSet D) (collapseConditionSet D)) (fun i => Fin.elim0 i)))

noncomputable abbrev reflectedProductPreorders (D : ZFSet) :
    (i : Fin 3) → Preorder (CodedCondition (reflectedProductPosets D i)) :=
  Fin.cases (forcingPreorder D) (Fin.cases (forcingPreorder D)
    (Fin.cases (productPreorder (P := collapseConditionSet D) (Q := collapseConditionSet D))
      (fun i => Fin.elim0 i)))

noncomputable abbrev reflectedProductExtra (D : ZFSet) : ℕ → ZFSet → ZFSet → ZFSet :=
  movingProductExtraFunctions (wordEquiv D []) (wordEquiv D [])

/-- Exact information needed after the shared ground has been constructed.
The theorem constructing this predicate is the realization obligation. -/
def ProductDiagram (M A K : ZFSet) : Prop :=
  FixedLogicalGroundProperties (P := collapseConditionSet K) M A ∧
  ∀ F : Order.PFilter (CodedCondition (ZFSet.prod (collapseConditionSet K) (collapseConditionSet K))),
    (∀ W ∈ M, CodedDense (ZFSet.prod (collapseConditionSet K) (collapseConditionSet K)) W →
      ∃ q ∈ F, q.val ∈ W) →
    (membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K)
      (leftFilter F)}) ⊨ membershipTheory) ∧
    (membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K)
      (rightFilter F)}) ⊨ membershipTheory) ∧
    ∀ X B : ZFSet, B ∈ M → X ⊆ B →
      X ∈ codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K) (leftFilter F)} →
      X ∈ codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K) (rightFilter F)} → X ∈ M

/-- Construct the actual same reflected ground used for bounded descent.
No counting hypothesis is imposed on the original domain D₀. -/
theorem exists_reflected_product_diagram (D₀ A : ZFSet)
    (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ S, ∃ D : S,
      D.val.value = D₀ ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ S) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ S) ∧
      (∀ n, finiteOrdinal n ∈ S) ∧
      omega ∈ S ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      ProductDiagram (transitiveModelSet e) A (collapseElement e D) := by
  classical
  let Ps := reflectedProductPosets D₀
  let pre := reflectedProductPreorders D₀
  let extra := reflectedProductExtra D₀
  let R := commonGroundPredicates Ps pre
  let f := movingCommonGroundFunctions Ps pre extra
  let := membershipExpansionStructure (mixedMembershipPredicates R) f
  obtain ⟨T,e,hPS,hOS,hs,hOld,hn,hAll,hExtra,hAr,hFacts⟩ :=
    exists_moving_common_zfc_ground Ps pre extra A hAc hAt (insert D₀ params) (hp.insert D₀)
  let S := expandedMembershipReduct T
  let M := transitiveModelSet e
  have hw : omega ∈ S := hs (omega_mem_seed _)
  have hDS : SetUniverse.mk D₀ ∈ S := hs (parameters_mem_seed
    (Or.inl (Set.mem_insert D₀ params)))
  let D : S := ⟨⟨D₀⟩,hDS⟩
  let Pc : S := ⟨⟨collapseConditionSet D₀⟩,hPS 0⟩
  let Oc : S := ⟨⟨forcingOrderTable (P := collapseConditionSet D₀)⟩,hOS 0⟩
  have hProd : SetUniverse.mk (ZFSet.prod Pc.val.value Pc.val.value) ∈ S := hPS 2
  let top := hullCollapseEmptyCondition hn D Pc rfl
  have hExtraTop : ∀ k (a b : S), SetUniverse.mk
      (movingProductExtraFunctions top.val top.val k a.val.value b.val.value) ∈ S := by
    intro k a b
    have he : top.val = wordEquiv D₀ [] := by
      apply CodedCondition.ext
      exact (collapseSequenceCode_nil D₀).symm
    rw [he]
    exact hExtra k a b
  have hLifts := movingProduct_nameLifts_mem_of_hull_closed e Pc Pc top top hExtraTop
  let Ti := commonFactorHull R f 0 T
  let := membershipExpansionStructure (R 0) f
  have hBase (k) (a b : expandedMembershipReduct Ti) : SetUniverse.mk
      (logicalHullFunctions (P := collapseConditionSet D₀) k a.val.value b.val.value) ∈
        expandedMembershipReduct Ti := by
    have h := hAll (2*(3*(2*k)+(0 : Fin 3).val)) a b
    change SetUniverse.mk (movingCommonGroundFunctions Ps pre extra (2*(3*(2*k)+0))
      a.val.value b.val.value) ∈ (T : Set SetUniverse) at h
    have heq := movingCommonComponentFunctions_encode Ps pre (0 : Fin 3) (2*k)
    change movingCommonComponentFunctions Ps pre (3*(2*k)+0) = _ at heq
    rw [movingCommonGroundFunctions_even,heq,operatorHullFunctions_even] at h
    exact h
  have hPart := movingProduct_leftPart_mem_of_hull_closed (R 0) f Ti e Pc Oc
    (collapseConditionSet D₀) top top.val rfl
    (logicalClausePredicates_zero (P := collapseConditionSet D₀))
    (logicalClausePredicates_one (P := collapseConditionSet D₀))
    (hBase 1) (hBase 2) hExtraTop
  let := movingConditionPreorder e Pc
  let eP := movingCollapseNativeOrderIso e hn hw D Pc rfl
  have heP : ∀ p, (eP p).val = p.val := movingCollapseNativeOrderIso_val e hn hw D Pc rfl
  have hTop : eP (movingConditionEquiv e Pc top) = wordEquiv (collapseElement e D) [] :=
    by
      apply CodedCondition.ext
      rw [heP]
      exact congrArg CodedCondition.val (movingCollapseConditionEquiv_empty e hn hw D Pc rfl)
  have hLiftCanon : ∀ σ ∈ M,
      leftLiftName (wordEquiv (collapseElement e D) []) σ ∈ M ∧
      rightLiftName (wordEquiv (collapseElement e D) []) σ ∈ M := by
    intro σ hσ
    have he : (wordEquiv (collapseElement e D) []).val = (movingConditionEquiv e Pc top).val := by
      rw [← hTop,heP]
    simpa only [leftLiftName,rightLiftName,he] using hLifts σ hσ
  have hPartCanon : ∀ (p : CodedCondition (collapseConditionSet (collapseElement e D))) σ B,
      σ ∈ M → B ∈ M → forcedNamePart (wordEquiv (collapseElement e D) []) p σ B ∈ M := by
    intro p σ B hσ hB
    have h := hPart (eP.symm p) σ B hσ hB
    have he := forcedNamePart_codePreserving eP heP (movingConditionEquiv e Pc top)
      (eP.symm p) σ B
    rw [hTop,OrderIso.apply_symm_apply] at he
    exact he.symm ▸ h
  obtain ⟨hprops0,hTruth0⟩ := hFacts 0
  have hprops : FixedLogicalGroundProperties (P := collapseConditionSet (collapseElement e D)) M A :=
    (movingCollapse_fixedLogicalGroundProperties e hn hw D Pc rfl M A).mp hprops0
  have hTruth := genericGroundDiagram_codePreserving eP heP M hTruth0
  let PProd := hullProductElement Pc Pc hProd
  let := movingConditionPreorder e PProd
  let eProd := movingCollapseProductNativeOrderIso e hn hw D Pc rfl hProd
  have heProd : ∀ p, (eProd p).val = p.val :=
    movingCollapseProductNativeOrderIso_val e hn hw D Pc rfl hProd
  have hTruthProd := genericGroundDiagram_codePreserving eProd heProd M (hFacts 2).2
  have hcopy := hprops
  obtain ⟨hc,ht,hTheory,_hAM,hAMsub,_hw,_hn,hPM,hOM,hNames,_rest⟩ := hcopy
  have hProdM := transitiveModel_prod_mem ht hTheory hPM hPM
  have hProdOM := transitiveModel_product_forcingOrderTable_mem ht hTheory hPM hPM hOM hOM
  have htop : ∀ p : CodedCondition (collapseConditionSet (collapseElement e D)),
      p ≤ wordEquiv (collapseElement e D) [] := by
    intro p
    rw [le_iff_subset,val_wordEquiv,collapseSequenceCode_nil]
    exact ZFSet.empty_subset _
  have hTopM : (wordEquiv (collapseElement e D) []).val ∈ M :=
    ht _ hPM (wordEquiv (collapseElement e D) []).mem
  refine ⟨S,e,D,rfl,hOld,?_,hn,hw,hAr,hprops,?_⟩
  · intro x hx
    exact hs (parameters_mem_seed (Or.inl (Set.mem_insert_of_mem D₀ hx)))
  · intro F hg
    have hGL := leftFilter_model_generic ht hTheory hPM F hg
    have hGR := rightFilter_model_generic ht hTheory hPM F hg
    obtain ⟨haL,_hlL,hzL⟩ := hTruth (leftFilter F) hGL
    obtain ⟨_haR,_hlR,hzR⟩ := hTruth (rightFilter F) hGR
    obtain ⟨haP,_hlP,_hzP⟩ := hTruthProd F hg
    refine ⟨hzL,hzR,?_⟩
    intro X B hB hXB hXL hXR
    exact bounded_codedExtension_intersection_mem M hc ht hProdM hProdOM
      (wordEquiv (collapseElement e D) []) htop
      (wordEquiv (collapseElement e D) []) htop F haP haL
      (fun σ hσ => (hLiftCanon σ hσ).1) (fun σ hσ => (hLiftCanon σ hσ).2)
      (fun x hx => (hNames _ hTopM x hx).1) hPartCanon X B hB hXB hXL hXR

end TuringJump.Models.CodedCollapse
