module

public import TuringJump.Models.ZF.OrdinalPreservation
public import TuringJump.Models.ZF.ForcingTruth
public import TuringJump.Models.IndexedCohen.NiceShapeCollapse

/-! Canonical names have their intended values for every ordinary first generic.
The counting triple is required for persistence, not for these name semantics. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing

theorem canonical_name_semantics_of_ordinary_generic
    {P : ZFSet} [Preorder (CodedCondition P)]
    (p0 : CodedCondition P) (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := P) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (hpS : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (RealK R Seed : expandedMembershipReduct T),
      let Pc : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pc
      let p := movingConditionEquiv e Pc (⟨p0,hpS⟩ : HullCondition (expandedMembershipReduct T) P)
      ∀ A : ZFSet,
      FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A →
      (∀ nu, nu ∈ collapseElement e RealK ↔ nu ∈ transitiveModelSet e ∧
        nu ⊆ ZFSet.prod (checkedNumeralNames p) (collapseElement e Pc)) →
      collapseElement e R = realCollectionName p (collapseElement e RealK) →
      collapseElement e Seed = codedRealSeedName p.val (collapseElement e R) →
      ∀ F : Order.PFilter (CodedCondition (collapseElement e Pc)), p ∈ F →
      (∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pc) D → ∃ q ∈ F, q.val ∈ D) →
      CanonicalFirstNameSemantics (transitiveModelSet e)
        {r | r ∈ genericFilterSet (collapseElement e Pc) F} p
        (collapseElement e R) (collapseElement e Seed) := by
  classical
  let U := realDefinitionFunctions (P := P) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  dsimp only
  intro T e hn hPS hOS hpS RealK R Seed A hProps hKR hR hSeed F hpF hg
  let S := expandedMembershipReduct T
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pc
  let p := movingConditionEquiv e Pc (⟨p0,hpS⟩ : HullCondition S P)
  let G := {r | r ∈ genericFilterSet (collapseElement e Pc) F}
  have hPair := candidateTripleGroundFunctions_pair p0 U
  obtain ⟨hcheck,huncheck⟩ := IndexedCohen.Coding.canonicalCounting_check_closure p0 U T
  have hEmbed (k) (a b : ZFSet) : f (8*k+7) a b = U k a b :=
    congrFun (congrFun (candidateTripleGroundFunctions_extra p0 U k) a) b
  have hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b := by
    intro k
    obtain ⟨j,hj⟩ := realDefinitionFunctions_contains_hierarchy (P := P) extra k
    exact ⟨8*j+7,fun a b => (hEmbed j a b).trans (hj a b)⟩
  have hfU : ∀ k, ∃ j, ∀ a b, f j a b = MovingUnionNameCollapse.collapseFunctions (P := P) k a b := by
    intro k
    obtain ⟨j,hj⟩ := realDefinitionFunctions_contains_union (P := P) extra k
    exact ⟨8*j+7,fun a b => (hEmbed j a b).trans (hj a b)⟩
  have hUser (k) (a b : S) : SetUniverse.mk (U k a.val.value b.val.value) ∈ S := by
    let := expandedMembershipReductStructure T
    let z : S := Language.Structure.funMap (L := expandedMembershipLanguage)
      (Sum.inr (⟨8*k+7,rfl⟩ : membershipExpansionLanguage.Functions 2)) ![a,b]
    exact (hEmbed k a.val.value b.val.value) ▸ z.property
  have hEx (k) (a b : S) : SetUniverse.mk
      (realDefinitionOperators (P := P) extra k a.val.value b.val.value) ∈ S := by
    have h := hUser (8*k+15) a b
    simpa only [U,realDefinitionFunctions_operator] using h
  have hfpos (k) (a b : S) : SetUniverse.mk
      (positiveRealNameHullFunctions (P := P) k a.val.value b.val.value) ∈ S := by
    cases k with
    | zero => exact hcheck a b
    | succ k =>
      cases k with
      | zero => exact huncheck a b
      | succ k => exact hEx 2 a b
  have hNativePositive := positiveRealName_native_closed_of_hull f T e hn hPS hOS hfpos
  have hNames := canonicalHierarchyName_native_mem f hPair hfH hfU T e hn hPS hOS
  have hGraphs := canonicalGraphName_native_mem f hPair hfH hfU T e hn hPS hOS
  have hPropsCopy := hProps
  obtain ⟨_,hMt,hMT,_,_,hwM,hNums,hPM,hOM,hChecks,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hMT).1
  obtain ⟨hAtomic,hLogical⟩ := forcing_truth_of_zf_model_generic hMt hZF hwM hPM hOM F hg
  have hpG : p.val ∈ G := (mem_genericFilterSet _ _ _).mpr ⟨p,hpF,rfl⟩
  have hpM : p.val ∈ transitiveModelSet e := hMt _ hPM p.mem
  have hCheckN (n : ℕ) : codedCheck p.val (finiteOrdinal n).value ∈ transitiveModelSet e :=
    (hChecks _ hpM _ (hNums n)).1
  have hCover (tau : ZFSet) (htau : tau ∈ transitiveModelSet e) : positiveRealName p tau ∈ collapseElement e RealK :=
    (hKR _).mpr ⟨hNativePositive p tau htau,positiveRealName_subset p tau⟩
  have hKRm : collapseElement e RealK ∈ transitiveModelSet e := (collapseElementEquiv e RealK).property
  have hRm : collapseElement e R ∈ transitiveModelSet e := (collapseElementEquiv e R).property
  have hSm : collapseElement e Seed ∈ transitiveModelSet e := (collapseElementEquiv e Seed).property
  have hEvalR := codedNameEval_realCollectionName_eq (transitiveModelSet e) hMt F hAtomic
    p hpG hCheckN (fun tau htau => hNativePositive p tau htau) (collapseElement e RealK) hKRm hCover
  rw [← hR] at hEvalR
  have hEvalSeed : codedNameEval G (collapseElement e Seed) =
      DefinableSubsets.realSeed (extensionRealObjects (transitiveModelSet e) G) := by
    rw [hSeed,codedNameEval_codedRealSeedName G p.val (collapseElement e R) hpG,hEvalR]
  have hRealN := (mem_codedExtension _ _ _).mpr ⟨_,hRm,hEvalR⟩
  have hSeedN := (mem_codedExtension _ _ _).mpr ⟨_,hSm,hEvalSeed⟩
  refine ⟨hEvalR,hEvalSeed,hRealN,hSeedN,?_⟩
  intro o ho
  have hoM := ordinal_mem_ground_zf hMt hZF hwM G ho (ZFSet.isOrdinal_toZFSet o)
  have hAllStages (a : Ordinal) (ha : a ≤ o) :
      canonicalHierarchyName (P := collapseElement e Pc) {x | x ∈ transitiveModelSet e}
        p.val (collapseElement e Seed) a ∈ transitiveModelSet e := by
    apply hNames p.val hpM (collapseElement e Seed) hSm a
    rcases ha.lt_or_eq with ha | rfl
    · exact hMt _ hoM (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
    · exact hoM
  have hEvalStage := eval_canonicalHierarchyName_of_stages_mem hMt F hLogical p hpF
    (collapseElement e Seed) o (fun a ha => hAllStages a ha.le)
  rw [hEvalSeed] at hEvalStage
  have hStageN := (mem_codedExtension _ _ _).mpr ⟨_,hAllStages o le_rfl,hEvalStage⟩
  refine ⟨hAllStages o le_rfl,hEvalStage,hStageN,?_⟩
  intro n phi v hv
  have hGraphM := hGraphs p.val hpM (collapseElement e Seed) hSm o hoM phi v hv
  have hEvalGraph := eval_canonicalGraphName hMt F hLogical p hpF (collapseElement e Seed)
    o hAllStages phi v hv
  dsimp only at hEvalGraph
  rw [hEvalSeed] at hEvalGraph
  exact ⟨hGraphM,hEvalGraph,(mem_codedExtension _ _ _).mpr ⟨_,hGraphM,hEvalGraph⟩⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
