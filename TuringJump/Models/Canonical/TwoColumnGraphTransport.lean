module

public import TuringJump.Models.Canonical.SourceGraphTransport
public import TuringJump.Models.Canonical.OrdinaryNameSemantics
public import TuringJump.Models.IndexedCohen.SemanticTransport
public import TuringJump.Models.IndexedCohen.TwoColumnFactorization
public import TuringJump.Models.IndexedCohen.FreshColumnCollapse
public import TuringJump.Models.IndexedCohen.HalfColumnSourceLift

/-! A protected real parameter is insensitive to changes in two fresh columns.
The entire generated extension must still agree for canonical graph transport. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohen.Coding
open SetForcing FirstOrder FirstOrder.Language

/-- No genericity assumption is needed for the support argument itself. -/
theorem niceName_value_eq_of_twoColumn_complement
    {I : ZFSet} (j₀ j₁ : ℕ ↪ I) {top : Condition I} {nu : ZFSet}
    (hNice : HasNiceShape top nu)
    (hFresh₀ : ∀ n, j₀ n ∉ nameSupport nu)
    (hFresh₁ : ∀ n, j₁ n ∉ nameSupport nu)
    (ht : (↑top.support : Set I) ⊆ twoColumnComplement j₀ j₁)
    (F H : Order.PFilter (CodedCondition (conditionSet I)))
    (hF : orderEquiv I top ∈ F) (hH : orderEquiv I top ∈ H)
    (hRest : restrictedPFilter (twoColumnComplement j₀ j₁) F =
      restrictedPFilter (twoColumnComplement j₀ j₁) H) :
    codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) nu =
      codedNameEval (CodedCondition.val '' (H : Set (CodedCondition (conditionSet I)))) nu := by
  have hs : nameSupport nu ⊆ twoColumnComplement j₀ j₁ := by
    intro i hi
    constructor
    · rintro ⟨n,rfl⟩
      exact hFresh₀ n hi
    · rintro ⟨n,rfl⟩
      exact hFresh₁ n hi
  rw [← eval_offBoth_restrictedPFilter j₀ j₁ hNice hs ht F hF,
    ← eval_offBoth_restrictedPFilter j₀ j₁ hNice hs ht H hH,hRest]

/-- Whole-fiber freshness protects both designated halves. The checked-child
anchor is the genuine greatest condition, independently of the graph anchor. -/
theorem niceName_value_eq_of_fresh_halfColumns
    {I : ZFSet} (j : ℕ ↪ I) {nu : ZFSet}
    (hNice : HasNiceShape (⊤ : Condition I) nu)
    (hFresh : ∀ n, j n ∉ nameSupport nu)
    (F H : Order.PFilter (CodedCondition (conditionSet I)))
    (hF : orderEquiv I ⊤ ∈ F) (hH : orderEquiv I ⊤ ∈ H)
    (hRest : restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F =
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) H) :
    codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet I)))) nu =
      codedNameEval (CodedCondition.val '' (H : Set (CodedCondition (conditionSet I)))) nu := by
  apply niceName_value_eq_of_twoColumn_complement (halfColumn j false) (halfColumn j true)
    hNice (halfColumn_fresh j hFresh false) (halfColumn_fresh j hFresh true) _ F H hF hH hRest
  intro i hi
  exact False.elim (Finset.notMem_empty i hi)

/-- Actual source nice syntax and whole-fiber freshness suffice after collapse;
no real-subset forcing premise or freshness of a later program condition is used. -/
theorem collapsed_niceName_value_eq_of_halfColumns
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let f := candidateTripleGroundFunctions p0 extra
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (_hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (nu : expandedMembershipReduct T)
      (p : CodedCondition (conditionSet K)) (tau : ZFSet)
      (_hNu : nu.val.value = niceRealName (forcingCCC K) (cohenTop K) p tau)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (_hFresh : ∀ n, j n ∉ nameSupport nu.val.value),
      let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let jc := collapsedColumnEmbedding e I j hj
      ∀ F H : Order.PFilter (CodedCondition (conditionSet (collapseElement e I))),
        orderEquiv (collapseElement e I) ⊤ ∈ F → orderEquiv (collapseElement e I) ⊤ ∈ H →
        restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) F =
          restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) H →
        codedNameEval (CodedCondition.val '' (F : Set (CodedCondition (conditionSet (collapseElement e I)))))
          (collapseElement e nu) =
        codedNameEval (CodedCondition.val '' (H : Set (CodedCondition (conditionSet (collapseElement e I)))))
          (collapseElement e nu) := by
  let f := candidateTripleGroundFunctions p0 extra
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP nu p tau hNu j hj hFresh
  let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
  let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
  have hNuM : SetUniverse.mk (niceRealName (forcingCCC K) (cohenTop K) p tau) ∈
      expandedMembershipReduct T := hNu ▸ nu.property
  have hNuId : (⟨⟨niceRealName (forcingCCC K) (cohenTop K) p tau⟩,hNuM⟩ :
      expandedMembershipReduct T) = nu := by
    apply Subtype.ext
    exact SetUniverse.ext hNu.symm
  have hNice := niceRealName_canonicalCounting_collapse K p0 extra T e hn hI p tau hNuM
  rw [hNuId] at hNice
  have hFreshNative : ∀ n, collapsedColumnEmbedding e I j hj n ∉ nameSupport (collapseElement e nu) := by
    intro n hi
    exact hFresh n (collapsedColumnEmbedding_mem_nameSupport e I j hj hn Ps nu rfl n hi)
  exact niceName_value_eq_of_fresh_halfColumns (collapsedColumnEmbedding e I j hj) hNice hFreshNative

end TuringJump.Models.IndexedCohen.Coding

namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding

/-- Transport the entire ordinary-generic contract, with its preorder pinned. -/
private theorem ordinarySemantics_of_conditionSet_eq
    (I P : ZFSet) (hP : P = conditionSet I) (M : ZFSet)
    (top : CodedCondition P) (R Seed : ZFSet) :
    letI := indexedCohenPreorderOfEq I P hP
    (∀ F : Order.PFilter (CodedCondition P), top ∈ F →
      (∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) →
      CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet P F} top R Seed) →
    ∀ F : Order.PFilter (CodedCondition (conditionSet I)), conditionEquivOfEq hP top ∈ F →
      (∀ D ∈ M, CodedDense (conditionSet I) D → ∃ q ∈ F, q.val ∈ D) →
      CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet (conditionSet I) F}
        (conditionEquivOfEq hP top) R Seed := by
  subst P
  exact fun h => h



/-- Actual source canonical-name transport under changes confined to the two
halves of a fresh whole fiber. Ordinary genericity constructs both canonical
semantics packages; only full extension equality and unchanged complement
trace remain application premises. Original ordinal parameters are transported by collapse. -/
theorem canonical_source_graph_value_eq_of_fresh_halfColumns
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (RealK R Seed nu Gamma O : expandedMembershipReduct T)
      (_hR : R.val.value = realCollectionName p0 (candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (beta : Ordinal) (_hO : O.val.value = beta.toZFSet)
      {k : ℕ} (a : Fin k → Ordinal) (As : Fin k → expandedMembershipReduct T)
      (_hAs : ∀ i, (As i).val.value = (a i).toZFSet)
      (phi : CodedCohen.Formula (k+3))
      (_hGamma : Gamma.val.value = ambientCanonicalGraphName p0 beta phi
        (normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet)))
      (niceP : CodedCondition (conditionSet K)) (tau : ZFSet)
      (_hNu : nu.val.value = niceRealName (forcingCCC K) (cohenTop K) niceP tau)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (_hFresh : ∀ n, j n ∉ protectedSupport nu.val.value (⊤ : Condition K)
        ((orderEquiv K).symm niceP)),
      let Ic : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let Pc : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
      let Top : HullCondition (expandedMembershipReduct T) (conditionSet K) := ⟨p0,hp0⟩
      let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
      letI := movingConditionPreorder e Pc
      ∀ (Old : ZFSet)
      (_hGround : FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) Old)
      (_hKR : ∀ x, x ∈ collapseElement e RealK ↔ x ∈ transitiveModelSet e ∧
        x ⊆ ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc Top)) (collapseElement e Pc))
      (_hNativeR : collapseElement e R = realCollectionName (movingConditionEquiv e Pc Top) (collapseElement e RealK))
      (_hNativeSeed : collapseElement e Seed = codedRealSeedName (L Top).val (collapseElement e R))
      (F H : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic)))),
      L Top ∈ F → L Top ∈ H →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ F, q.val ∈ D) →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ H, q.val ∈ D) →
      (let jc := collapsedColumnEmbedding e Ic j hj
       restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) F =
         restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) H) →
      codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F} =
        codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ H} →
      codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma) =
        codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Gamma) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO k a As hAs phi hGamma niceP tau hNu j hj hFresh
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let := movingConditionPreorder e Pc
  intro Old hGround hKR hNativeR hNativeSeed F H htF htH hgF hgH hRest hN
  let M := transitiveModelSet e
  let GF : Set ZFSet := {q | q ∈ genericFilterSet _ F}
  let GH : Set ZFSet := {q | q ∈ genericFilterSet _ H}
  have hPc := collapseElement_indexedCohenConditionSet e hn Ic Pc rfl
  have hSeedMoving : collapseElement e Seed = codedRealSeedName
      (movingConditionEquiv e Pc Top).val (collapseElement e R) := hNativeSeed
  have hAll := canonical_name_semantics_of_ordinary_generic p0 extra T e hn hP hOS hp0
    RealK R Seed Old hGround hKR hNativeR hSeedMoving
  have hAllLiteral : ∀ V : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic))),
      L Top ∈ V →
      (∀ D ∈ M, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ V, q.val ∈ D) →
      CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet _ V} (L Top)
        (collapseElement e R) (collapseElement e Seed) := by
    change (∀ V : @Order.PFilter _ (movingConditionPreorder e Pc), _ ) at hAll
    rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hAll
    exact ordinarySemantics_of_conditionSet_eq _ _ hPc M (movingConditionEquiv e Pc Top)
      (collapseElement e R) (collapseElement e Seed) hAll
  have hSemF := hAllLiteral F htF hgF
  have hSemH := hAllLiteral H htH hgH
  have hTopF : orderEquiv (collapseElement e Ic) ⊤ ∈ F := Order.PFilter.mem_of_le (by
    apply (orderEquiv (collapseElement e Ic)).symm.le_iff_le.mp
    simpa only [OrderIso.symm_apply_apply] using
      (le_top : (orderEquiv (collapseElement e Ic)).symm (L Top) ≤ ⊤)) htF
  have hTopH : orderEquiv (collapseElement e Ic) ⊤ ∈ H := Order.PFilter.mem_of_le (by
    apply (orderEquiv (collapseElement e Ic)).symm.le_iff_le.mp
    simpa only [OrderIso.symm_apply_apply] using
      (le_top : (orderEquiv (collapseElement e Ic)).symm (L Top) ≤ ⊤)) htH
  have hNuValues := collapsed_niceName_value_eq_of_halfColumns K p0 U T e hn hI hP nu
    niceP tau hNu j hj (fun n hi => hFresh n (Or.inl (Or.inl hi))) F H hTopF hTopH hRest
  have hLabels (V : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic)))) :
      {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) V} =
        CodedCondition.val '' (V : Set (CodedCondition (conditionSet (collapseElement e Ic)))) := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image]
    rfl
  rw [← hLabels F,← hLabels H] at hNuValues
  have hCollapse := collapse_canonical_source_graph p0 extra T e hn hP hOS hp0 R Seed nu Gamma O
    hR hSeed beta hO a As hAs phi hGamma
  dsimp only at hCollapse
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hCollapse
  rw [IndexedCohen.SemanticTransport.canonicalGraphName_of_conditionSet_eq _ _ hPc] at hCollapse
  have hGroundLiteral := hGround
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hGroundLiteral
  have hGL := (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq
    _ _ hPc M Old).mp hGroundLiteral
  have hOrd : O.val.value.IsOrdinal := hO ▸ ZFSet.isOrdinal_toZFSet beta
  have hCode := collapseElement_toZFSet_rank e O hOrd
  have hoM : (collapseElement e O).rank.toZFSet ∈ M := by
    rw [hCode]
    exact (collapseElementEquiv e O).property
  have hGLCopy := hGL
  obtain ⟨_,hM,_,_,_,_,_,hPM,_,hChecks,_⟩ := hGLCopy
  have hTopM := hM _ hPM (L Top).mem
  have hTopGF : (L Top).val ∈ GF := (mem_genericFilterSet _ _ _).mpr ⟨L Top,htF,rfl⟩
  have hTopGH : (L Top).val ∈ GH := (mem_genericFilterSet _ _ _).mpr ⟨L Top,htH,rfl⟩
  have hMN := subset_codedExtension M GF (L Top).val hTopGF
    (fun x hx => (hChecks _ hTopM x hx).1)
  have hSame := normalizedGraph_value_eq_of_same_extension hGL (L Top) hTopGF hTopGH
    (collapseElement e R) (collapseElement e Seed) (collapseElement e nu)
    (collapseElementEquiv e R).property (collapseElementEquiv e nu).property
    hSemF hSemH hN hNuValues (collapseElement e O).rank (hMN hoM) phi
    (fun i => collapseElement e (As i)) (fun i => (collapseElementEquiv e (As i)).property)
  rw [hCollapse]
  exact hSame

end TuringJump.Models.DefinabilityName.CanonicalCollapse
