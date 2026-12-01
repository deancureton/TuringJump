module

public import TuringJump.Models.Persistent.CountingTripleExtension
public import TuringJump.Models.Canonical.DefinableGraphNameCollapse
public import TuringJump.Models.Moving.GlobalAutomorphism

/-! External persistence and canonical whole-real hierarchy semantics in one
actual counting ground. The strict real-name candidates and the looser counting
candidates are distinct original sets. No desired name closure, map, or finite
automorphism definition is a hypothesis of the final constructor. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing

/-- Actual canonical-name values in one first extension. Raw finite-formula
semantics alone do not assert that its free parameter values lie in the stage. -/
def CanonicalFirstNameSemantics {P : ZFSet} [Preorder (CodedCondition P)]
    (M : ZFSet) (G : Set ZFSet) (t : CodedCondition P) (R Seed : ZFSet) : Prop :=
  codedNameEval G R = extensionRealObjects M G ∧
  codedNameEval G Seed = DefinableSubsets.realSeed (extensionRealObjects M G) ∧
  extensionRealObjects M G ∈ codedExtension M G ∧
  DefinableSubsets.realSeed (extensionRealObjects M G) ∈ codedExtension M G ∧
  ∀ o : Ordinal, o.toZFSet ∈ codedExtension M G →
    let stage := canonicalHierarchyName (P := P) {x | x ∈ M} t.val Seed o
    stage ∈ M ∧
    codedNameEval G stage = DefinableSubsets.realHierarchy (extensionRealObjects M G) o ∧
    DefinableSubsets.realHierarchy (extensionRealObjects M G) o ∈ codedExtension M G ∧
    ∀ {n} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      let graph := canonicalGraphName (P := P) {x | x ∈ M} t.val Seed o phi v
      let value := (DefinableSubsets.realHierarchy (extensionRealObjects M G) o).sep
        (fun x => phi.Realize (DefinableSubsets.realHierarchy (extensionRealObjects M G) o)
          (Fin.snoc (codedNameEval G ∘ v) x))
      graph ∈ M ∧ codedNameEval G graph = value ∧ value ∈ codedExtension M G

/-- One constructed automorphism, including actual external persistence, on
exactly the degrees of all reals of N, agreeing with pi on every old degree. -/
def PersistentWholeNativePiExtensionAt (N : ZFSet) (I : Order.Ideal ClassicalDegree)
    (pi : ClassicalDegree ≃o ClassicalDegree) : Prop :=
  ∃ J : Order.Ideal ClassicalDegree,
    (∀ d, d ∈ J ↔ ∃ X : Set ℕ, realSet X ∈ N ∧ ClassicalDegree.ofSet X = d) ∧
    ∃ hJ : (J : Set ClassicalDegree).Countable,
      (∀ d ∈ J, ClassicalDegree.jump d ∈ J) ∧ ∃ hIJ : I ≤ J, ∃ sigma : J ≃o J,
        ClassicalDegree.Persistent sigma ∧ canonicalDegreeMapGraph hJ sigma ∈ N ∧
        ∀ a : I, (sigma ⟨a.val,hIJ a.property⟩).val = pi a.val

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- Construct canonical semantics and an externally persistent whole current
map in the same first extension, from any original pi and forcing anchor.
The old restriction is chosen after the ground and before every generic. -/
theorem exists_canonicalCounting_outer_ground (p0 : CodedCondition P)
    (pi : ClassicalDegree ≃o ClassicalDegree) (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P))
      (candidateTripleGroundFunctions p0 (realDefinitionFunctions (P := P) extra))
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T,
    ∃ hPS : SetUniverse.mk P ∈ expandedMembershipReduct T,
    ∃ CountK Q : expandedMembershipReduct T,
    ∃ hpS : SetUniverse.mk p0.val ∈ expandedMembershipReduct T,
    ∃ hQ : Q.val.value = CodedCollapse.collapseConditionSet CountK.val.value,
    ∃ hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T,
    ∃ _hw : omega ∈ expandedMembershipReduct T,
    ∃ _hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T,
    ∃ RealK R Seed D H : expandedMembershipReduct T,
      CountK.val.value = ZFSet.powerset (internalRealNameBound p0) ∧
      RealK.val.value = candidateRealNames p0 ∧
      R.val.value = realCollectionName p0 (candidateRealNames p0) ∧
      Seed.val.value = codedRealSeedName p0.val R.val.value ∧
      D.val.value = SetDegreeObjects.allDegreeObjects ∧
      H.val.value = GlobalDegreeExtension.globalGraph pi ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      (∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      let Pc : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pc
      letI := collapsePreorderOfEq CountK.val.value Q.val.value hQ
      letI := movingConditionPreorder e Q
      let p := movingConditionEquiv e Pc ⟨p0,hpS⟩
      let q := movingConditionEquiv e Q (hullCollapseEmptyCondition hn CountK Q hQ)
      FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A ∧
      (∀ nu, nu ∈ collapseElement e RealK ↔ nu ∈ transitiveModelSet e ∧
        nu ⊆ ZFSet.prod (checkedNumeralNames p) (collapseElement e Pc)) ∧
      collapseElement e R = realCollectionName p (collapseElement e RealK) ∧
      collapseElement e Seed = codedRealSeedName p.val (collapseElement e R) ∧
      ∃ eQ : CodedCondition (collapseElement e Q) ≃o
          CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e CountK)),
        (∀ r, (eQ r).val = r.val) ∧ eQ q = CodedCollapse.wordEquiv (collapseElement e CountK) [] ∧
        CandidateCountingTripleOutcome (transitiveModelSet e) (collapseElement e CountK) p q eQ ∧
        ∃ I : Order.Ideal ClassicalDegree, ∃ hI : (I : Set ClassicalDegree).Countable,
          ∃ rho : I ≃o I,
            (∀ d, d ∈ I ↔ SetUniverse.mk (SetDegreeObjects.degreeObject d) ∈ expandedMembershipReduct T) ∧
            (∀ a : I, (rho a).val = pi a.val) ∧
            collapseElement e H = canonicalDegreeMapGraph hI rho ∧ ClassicalDegree.Persistent rho ∧
            ∀ F : Order.PFilter (CodedCondition (ZFSet.prod
                (ZFSet.prod (collapseElement e Pc) (collapseElement e Q)) (collapseElement e Q))),
              productCondition (productCondition p q) q ∈ F →
              (∀ E ∈ transitiveModelSet e, CodedDense (ZFSet.prod
                  (ZFSet.prod (collapseElement e Pc) (collapseElement e Q)) (collapseElement e Q)) E →
                ∃ r ∈ F, r.val ∈ E) →
              let G := {r | r ∈ genericFilterSet (collapseElement e Pc) (leftFilter (leftFilter F))}
              CanonicalFirstNameSemantics (transitiveModelSet e) G p (collapseElement e R) (collapseElement e Seed) ∧
              PersistentWholeNativePiExtensionAt (codedExtension (transitiveModelSet e) G) I pi := by
  classical
  let U := realDefinitionFunctions (P := P) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  let C0 := checkedNumeralNames p0
  let B0 := ZFSet.prod C0 P
  let KR0 := candidateRealNames p0
  let pars := insert C0 (insert B0 (insert KR0 (insert SetDegreeObjects.allDegreeObjects
    (insert (GlobalDegreeExtension.globalGraph pi) params))))
  obtain ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,hcheck,huncheck,hCheckEq,
      hCountK0,hOld,hRetain,hAr,hUser,eQ,heQ,hq,hCountK,hProps,hLifts,hTransport,hTruthP,hOutcome⟩ :=
    exists_candidateCounting_triple_expanded_ground p0 U A hAc hAt pars
      (((((hp.insert _).insert _).insert _).insert _).insert _)
  let S := expandedMembershipReduct T
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pc
  let := collapsePreorderOfEq CountK.val.value Q.val.value hQ
  let := movingConditionPreorder e Q
  let topP : HullCondition S P := ⟨p0,hpS⟩
  let p := movingConditionEquiv e Pc topP
  let q := movingConditionEquiv e Q (hullCollapseEmptyCondition hn CountK Q hQ)
  let C : S := ⟨⟨C0⟩,hRetain _ (by simp [pars])⟩
  let B : S := ⟨⟨B0⟩,hRetain _ (by simp [pars])⟩
  let RealK : S := ⟨⟨KR0⟩,hRetain _ (by simp [pars])⟩
  let D : S := ⟨⟨SetDegreeObjects.allDegreeObjects⟩,hRetain _ (by simp [pars])⟩
  let H : S := ⟨⟨GlobalDegreeExtension.globalGraph pi⟩,hRetain _ (by simp [pars])⟩
  have hPair : ∀ a b, f 0 a b = ZFSet.pair a b := candidateTripleGroundFunctions_pair p0 U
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
  have hEx (k) (a b : S) : SetUniverse.mk
      (realDefinitionOperators (P := P) extra k a.val.value b.val.value) ∈ S := by
    have h := hUser (8*k+15) a b
    simpa only [U,realDefinitionFunctions_operator] using h
  have hpos (r : HullCondition S P) (tau : S) : SetUniverse.mk
      (positiveRealName r.val tau.val.value) ∈ S := by
    simpa only [realDefinitionOperators,realCollectionNameHullFunctions,hullConditionElement_value,
      dite_eq_left r.val.mem] using hEx 2 (hullConditionElement r) tau
  have hcollection (r : HullCondition S P) (V : S) : SetUniverse.mk
      (realCollectionName r.val V.val.value) ∈ S := by
    simpa only [realDefinitionOperators,realCollectionNameHullFunctions,hullConditionElement_value,
      dite_eq_left r.val.mem] using hEx 3 (hullConditionElement r) V
  let R : S := ⟨⟨realCollectionName p0 KR0⟩,hcollection topP RealK⟩
  let Seed : S := ⟨⟨codedRealSeedName p0.val R.val.value⟩,hEx 4 (hullConditionElement topP) R⟩
  have hKR (nu : ZFSet) : nu ∈ collapseElement e RealK ↔ nu ∈ transitiveModelSet e ∧
      nu ⊆ ZFSet.prod (checkedNumeralNames p) (collapseElement e Pc) :=
    collapseElement_candidateRealNames_internal e hn hPS topP hcheck huncheck C B RealK rfl rfl rfl nu
  have hNorm (top : CodedCondition P) (tau : ZFSet) : f 255 top.val tau = positiveRealName top tau := by
    rw [show 255 = 8*31+7 from rfl,hEmbed]
    exact realDefinitionFunctions_normalization extra top tau
  have hR := collapseElement_realCollectionName_moving f 255 hNorm T e hn hPS hOS
    hcheck huncheck hpos hcollection topP RealK
  have hSeed : collapseElement e Seed = codedRealSeedName p.val (collapseElement e R) :=
    collapseElement_realDefinitionSeed e hn hw extra hEx (hullConditionElement topP) R Seed rfl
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
  have hr : ∀ X : S, SetUniverse.mk X.val.value.rank.toZFSet ∈ S := by
    intro X
    have h := hUser 7 X X
    change SetUniverse.mk (realDefinitionFunctions (P := P) extra 7 X.val.value X.val.value) ∈ S at h
    rw [realDefinitionFunctions,show 7 = 4*1+3 from rfl,movingZfcHullFunctions_extra] at h
    exact h
  have hNoNew (G : Set ZFSet) (x : ZFSet) (hx : x ∈ codedExtension (transitiveModelSet e) G)
      (ho : x.IsOrdinal) : x ∈ transitiveModelSet e := ordinal_mem_moving_ground e hr G hx ho
  let ar := movedArithmeticIndices e hn hw hAr
  let I := movedDegreeIdeal e hn hw ar.val.1 ar.val.2 ar.property
  have hI : (I : Set ClassicalDegree).Countable := natSetDegreeIdeal_countable _ _ _ _ _ _ _
  obtain ⟨rho,hRho,hGraph,hPersistent⟩ := exists_moved_global_restriction e hn hw
    ar.val.1 ar.val.2 ar.property pi D H rfl rfl
  have hOldGraphM : canonicalDegreeMapGraph hI rho ∈ transitiveModelSet e := by
    rw [← hGraph]
    exact (collapseElementEquiv e H).property
  refine ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H,hCountK0,rfl,rfl,rfl,rfl,rfl,
    hOld,?_,hAr,?_,hProps,hKR,hR,hSeed,eQ,heQ,hq,hOutcome,I,hI,rho,?_,hRho,hGraph,hPersistent,?_⟩
  · intro x hx
    exact hRetain x (by simp only [pars,Set.mem_insert_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
  · intro k a b
    exact hEx (k+8) a b
  · exact fun d => movedDegreeIdeal_mem_iff_retained e hn hw ar.val.1 ar.val.2 ar.property D rfl d
  · intro F hAnchor hg
    let FG := leftFilter (leftFilter F)
    let G := {r | r ∈ genericFilterSet (collapseElement e Pc) FG}
    let N := codedExtension (transitiveModelSet e) G
    have hPropsCopy := hProps
    obtain ⟨hcM,hMt,hMT,_,_,hwM,hNums,hPM,_,hChecks,_⟩ := hPropsCopy
    have hQM : collapseElement e Q ∈ transitiveModelSet e := (collapseElementEquiv e Q).property
    have hgPair := (shared_pairFilters_model_generic (P := collapseElement e Pc)
      (Q := collapseElement e Q) hMt hMT hPM hQM F hg).1
    have hgFirst := leftFilter_model_generic hMt hMT hQM (leftFilter F) hgPair
    obtain ⟨hAtomic,hLogical,hTN⟩ := hTruthP FG hgFirst
    have hpF : p ∈ FG := ⟨q,⟨q,hAnchor⟩⟩
    have hpG : p.val ∈ G := (mem_genericFilterSet _ _ _).mpr ⟨p,hpF,rfl⟩
    have hpM : p.val ∈ transitiveModelSet e := hMt _ hPM p.mem
    have hCheckN (n : ℕ) : codedCheck p.val (finiteOrdinal n).value ∈ transitiveModelSet e :=
      (hChecks _ hpM _ (hNums n)).1
    have hCover (tau : ZFSet) (htau : tau ∈ transitiveModelSet e) : positiveRealName p tau ∈ collapseElement e RealK :=
      (hKR _).mpr ⟨hNativePositive p tau htau,positiveRealName_subset p tau⟩
    have hKRm : collapseElement e RealK ∈ transitiveModelSet e := (collapseElementEquiv e RealK).property
    have hRm : collapseElement e R ∈ transitiveModelSet e := (collapseElementEquiv e R).property
    have hSm : collapseElement e Seed ∈ transitiveModelSet e := (collapseElementEquiv e Seed).property
    have hEvalR := codedNameEval_realCollectionName_eq (transitiveModelSet e) hMt FG hAtomic
      p hpG hCheckN (fun tau htau => hNativePositive p tau htau) (collapseElement e RealK) hKRm hCover
    rw [← hR] at hEvalR
    have hEvalSeed : codedNameEval G (collapseElement e Seed) =
        DefinableSubsets.realSeed (extensionRealObjects (transitiveModelSet e) G) := by
      rw [hSeed,codedNameEval_codedRealSeedName G p.val (collapseElement e R) hpG,hEvalR]
    have hRealN := (mem_codedExtension _ _ _).mpr ⟨_,hRm,hEvalR⟩
    have hSeedN := (mem_codedExtension _ _ _).mpr ⟨_,hSm,hEvalSeed⟩
    have hPersistentNative := persistentNativeExtensionAt_of_tripleOutcome (transitiveModelSet e)
      (collapseElement e CountK) A p q eQ hq hProps
      (fun sigma hSigma => (hLifts sigma hSigma).1) hOutcome hI rho hPersistent
      (natSetDegreeIdeal_jump_zero _ _ _ _ _ _ _) hOldGraphM F hAnchor hg
    obtain ⟨J,hCoverage,hJ,hJump,hIJ,sigma,hSigma,hExt,hSigmaGraph⟩ := hPersistentNative
    refine ⟨⟨hEvalR,hEvalSeed,hRealN,hSeedN,?_⟩,
      J,hCoverage,hJ,hJump,hIJ,sigma,hSigma,hSigmaGraph,fun a => (hExt a).trans (hRho a)⟩
    intro o ho
    have hoM := hNoNew G _ ho (ZFSet.isOrdinal_toZFSet o)
    have hAllStages (a : Ordinal) (ha : a ≤ o) :
        canonicalHierarchyName (P := collapseElement e Pc) {x | x ∈ transitiveModelSet e}
          p.val (collapseElement e Seed) a ∈ transitiveModelSet e := by
      apply hNames p.val hpM (collapseElement e Seed) hSm a
      rcases ha.lt_or_eq with ha | rfl
      · exact hMt _ hoM (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      · exact hoM
    have hEvalStage := eval_canonicalHierarchyName_of_stages_mem hMt FG hLogical p hpF
      (collapseElement e Seed) o (fun a ha => hAllStages a ha.le)
    rw [hEvalSeed] at hEvalStage
    have hStageN := (mem_codedExtension _ _ _).mpr ⟨_,hAllStages o le_rfl,hEvalStage⟩
    refine ⟨hAllStages o le_rfl,hEvalStage,hStageN,?_⟩
    intro n phi v hv
    have hGraphM := hGraphs p.val hpM (collapseElement e Seed) hSm o hoM phi v hv
    have hEvalGraph := eval_canonicalGraphName hMt FG hLogical p hpF (collapseElement e Seed)
      o hAllStages phi v hv
    dsimp only at hEvalGraph
    rw [hEvalSeed] at hEvalGraph
    exact ⟨hGraphM,hEvalGraph,(mem_codedExtension _ _ _).mpr ⟨_,hGraphM,hEvalGraph⟩⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
