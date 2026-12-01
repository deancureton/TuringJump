module

public import TuringJump.Models.SourcePrograms.SelectedSourceProgram
public import TuringJump.Models.Canonical.SourceProgramRehull
public import TuringJump.Models.IndexedCohen.ElementaryColumnLookup
public import TuringJump.Models.Native.FiveActionSeed

/-! The initial actual five-action native seed. One native map is selected from
four at the original nice condition; all five program images use that same map,
base, original source word and program index. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing
open CohenProgramImageForcing ZFNativeDegreeIdeal IndexedCohenAdaptiveReal
open Native.FiveActionSeed IndexedCohenSeedColumns CohenInsertion Coding Forcing OracleArithmetic

/-- Output of the actual construction. The five actions and the finite
arithmetic guard are conclusions, with no global-map assertion on the new Y. -/
def NativeFiveActionOutcome (N Graph : ZFSet)
    (I0 : Order.Ideal ClassicalDegree) (rho0 : I0 ≃o I0)
    (B : Set ℕ) (c : RelativeCode) (Y G H : Set ℕ) : Prop :=
  ∃ hN : N.IsTransitive, ∃ hZF : membershipSetStructure N ⊨ membershipZFTheory,
  ∃ hw : omega.value ∈ N,
  ∃ sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw,
    (∀ z : ZFSet, z ∈ Graph ↔ ∃ a : nativeIdeal hN hZF hw,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (sigma a).val) = z) ∧
    ∃ hOld : I0 ≤ nativeIdeal hN hZF hw,
      (∀ a : I0, (sigma ⟨a.val,hOld a.property⟩).val = (rho0 a).val) ∧
      ∃ hB : ClassicalDegree.ofSet B ∈ nativeIdeal hN hZF hw,
        (sigma ⟨ClassicalDegree.ofSet B,hB⟩).val = ClassicalDegree.jump ⊥ ∧
        ArithmeticallyCohenGeneric (jumpOracle 5 B) (setJoin Y (setJoin G H)) ∧
        (∀ Z ∈ ({Y,G,H,insertSet Y G,insertSet Y H} : Set (Set ℕ)),
          ∃ hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN hZF hw,
            realSet (InsertionFunctional.functionalOutput (jumpOracle 5 B) c Z) ∈ N ∧
            RelativeCode.eval (oracle (setJoin (jumpOracle 5 B) Z)) c =
              oracle (InsertionFunctional.functionalOutput (jumpOracle 5 B) c Z) ∧
            ClassicalDegree.ofSet (InsertionFunctional.functionalOutput (jumpOracle 5 B) c Z) =
              (sigma ⟨ClassicalDegree.ofSet Z,hZ⟩).val) ∧
        ∃ p : List Bool,
          InitialSegment p (setReal (setJoin Y (setJoin G H))) ∧
          ArithmeticCohen.Forces (jumpOracle 5 B) ArithmeticCohen.guardedPrincipalMeetFormula
            (InsertionFunctional.imageIndices c) p

/-- All source and hull inputs here are actual lower source witnesses.
No native automorphism, five action law, program representation, or arithmetic
guard is an input. The original ordinary generic is anchored only at qOff. -/
theorem exists_native_five_action_seed_of_source_program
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
        ((orderEquiv K).symm niceP))
      (_hw : omega ∈ expandedMembershipReduct T)
      (H0 Col Bs Base5 Js : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName (halfColumn j false))
      (B : Set ℕ) (_hBs : Bs.val.value = realSet B)
      (_hBase5 : Base5.val.value = realSet (TuringJump.Coding.jumpOracle 5 B))
      (_hJs : Js.val.value = realSet (setJump ∅))
      (index : ℕ) (q0 : CodedCondition (conditionSet K))
      (hq : SetUniverse.mk q0.val ∈ expandedMembershipReduct T)
      (_hQNice : q0 ≤ niceP)
      (_hFour : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B q0)
      (_hProgram : Forces Set.univ programImageCode
        (programImageNames p0.val B (columnName (halfColumn j false)) Gamma.val.value index) q0)
      (_hNice : SetUniverse.mk niceP.val ∈ expandedMembershipReduct T)
      (_hNiceTop : niceP ≤ p0)
      (_hFourNice : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B niceP)
      (J : expandedMembershipReduct T)
      (_hJ : J.val.value = columnIndexFunctionGraph j),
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
      (F : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic)))),
      (let off := twoColumnComplement (halfColumn (collapsedColumnEmbedding e Ic j hj) false)
         (halfColumn (collapsedColumnEmbedding e Ic j hj) true)
       includeRestricted off (projectCondition off
         (L (⟨q0,hq⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)))) ∈ F) →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ F, q.val ∈ D) →
      ∀ (I0 : Order.Ideal ClassicalDegree) (hCount0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0),
      collapseElement e H0 = canonicalDegreeMapGraph hCount0 rho0 →
      NativeFiveActionOutcome
        (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F})
        (codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma)) I0 rho0 B
        (Coding.BinaryGeneric.prependFunctionalCode (chosenSourceColumnPrefix (halfColumn j false) q0)
          (RelativeCode.ofNat index))
        (seedSourceReal (collapsedColumnEmbedding e Ic j hj) F)
        (seedLeftReal (collapsedColumnEmbedding e Ic j hj) F)
        (seedRightReal (collapsedColumnEmbedding e Ic j hj) F) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO k a As hAs phi hGamma
    niceP tau hNu j hj hFresh hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hQNice
    hFour hProgram hNice hNiceTop hFourNice J hJ Old hGround hKR hNativeR hNativeSeed F hqF hgF
    I0 hCount0 rho0 hH0
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let Q : HullCondition S (conditionSet K) := ⟨q0,hq⟩
  let Nice : HullCondition S (conditionSet K) := ⟨niceP,hNice⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let M := transitiveModelSet e
  let jc := collapsedColumnEmbedding e Ic j hj
  let off := twoColumnComplement (halfColumn jc false) (halfColumn jc true)
  let word := chosenSourceColumnPrefix (halfColumn j false) q0
  let code := BinaryGeneric.prependFunctionalCode word (RelativeCode.ofNat index)
  let := movingConditionPreorder e Pc
  have hNiceSupport := niceCondition_support_off_halfColumns e hn Ic Pc rfl nu j hj Nice hFresh
  have hQNiceNative : L Q ≤ L Nice := L.monotone (show Q ≤ Nice from hQNice)
  have hOffNice : includeRestricted off (projectCondition off (L Q)) ≤ L Nice :=
    IndexedCohenReservoirTransport.complement_anchor_le off (L Q) (L Nice) hQNiceNative
      (fun i hi => hNiceSupport hi)
  have hNiceF : L Nice ∈ F := F.mem_of_le hOffNice hqF
  have hqp : q0 ≤ p0 := hQNice.trans hNiceTop
  have hGroundLiteral := hGround
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hGroundLiteral
  have hGL := (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq
    _ _ (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl) M Old).mp hGroundLiteral
  have hGLCopy := hGL
  obtain ⟨_,hM,hT,_,_,hwM,_,hPM,hOM,_,_⟩ := hGLCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have hAM : realSet (jumpOracle 5 B) ∈ M := by
    have hA := (modelCollapse_internalReal e hn
      ⟨Base5,hBase5.symm ▸ realSet_subset_omega (jumpOracle 5 B)⟩).trans hBase5
    exact hA ▸ (collapseElementEquiv e Base5).property
  have hJM : columnIndexFunctionGraph jc ∈ M := by
    rw [← collapseElement_columnIndexFunctionGraph e Ic j hj hn J hJ]
    exact (collapseElementEquiv e J).property
  have ha := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j false)
    (fun n => hj (2*n)) Q
  have hb := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j true)
    (fun n => hj (2*n+1)) Q
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at ha
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj true] at hb
  have hPresent := exists_five_program_presentations (I := collapseElement e Ic) hM hZF hwM
    (collapseElementEquiv e Ic).property hPM hOM jc hJM
    word (chosenSourceColumnPrefix (halfColumn j true) q0) F hgF (L Q) hqF ha hb
  obtain ⟨hN,hZFNative,hω,hB,hDef,sigma,hGraph,hOld,hAgree,hBase⟩ :=
    exists_native_map_of_source_four K p0 extra T e hn hw hI hP hOS hp0 Old hGround
      R Gamma H0 Bs Js B hBs hJs Nice hNiceTop hFourNice F hNiceF hgF I0 hCount0 rho0 hH0
  have hTriple := seedTriple_arithmeticallyCohenGeneric (I := collapseElement e Ic) hM hZF hwM
    (jumpOracle 5 B) hAM (collapseElementEquiv e Ic).property hPM jc hJM F hgF
  have hImages : ∀ Z ∈ seedInputs jc F,
      ∃ hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN hZFNative hω,
        realSet (InsertionFunctional.functionalOutput (jumpOracle 5 B) code Z) ∈
          codedExtension M {q | q ∈ genericFilterSet _ F} ∧
        RelativeCode.eval (oracle (setJoin (jumpOracle 5 B) Z)) code =
          oracle (InsertionFunctional.functionalOutput (jumpOracle 5 B) code Z) ∧
        ClassicalDegree.ofSet (InsertionFunctional.functionalOutput (jumpOracle 5 B) code Z) =
          (sigma ⟨ClassicalDegree.ofSet Z,hZ⟩).val := by
    intro Z hZ
    obtain ⟨H,hgH,hqH,hSame,hRest,hValue⟩ := hPresent Z hZ
    have htF : L Top ∈ F := F.mem_of_le
      (L.monotone (show Nice ≤ Top from hNiceTop)) hNiceF
    have htH : L Top ∈ H := H.mem_of_le
      (L.monotone (show Q ≤ Top from hqp)) hqH
    have hGraphEq := canonical_source_graph_value_eq_of_fresh_halfColumns K p0 extra T e hn hI hP
      hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
      Old hGround hKR hNativeR hNativeSeed F H htF htH hgF hgH hRest.symm hSame
    have hGraphH : ∀ z, z ∈ codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) H} (collapseElement e Gamma) ↔
        ∃ a : nativeIdeal hN hZFNative hω,
          ZFSet.pair (SetDegreeObjects.degreeObject a.val)
            (SetDegreeObjects.degreeObject (sigma a).val) = z := by
      rw [← hGraphEq]
      exact hGraph
    obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
    have hColCollapse := collapseElement_columnName e hn hcheck huncheck Ic (halfColumn j false)
      (fun n => hj (2*n)) Col hCol
    rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at hColCollapse
    have hColumn : codedNameEval {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) H} (collapseElement e Col) =
        realSet (BinaryGeneric.prependSet word Z) := by
      rw [genericFilter_labels_eq,hColCollapse,eval_columnName_pFilter]
      exact congrArg realSet hValue
    obtain ⟨hZmem,X,hX,hTotal,hImage⟩ := exists_inserted_program_image_of_represented_generic
      K p0 extra T e hn hw hI hP hOS hp0 Old hGround (halfColumn j false) (fun n => hj (2*n))
      R Gamma H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index Q (show Q ≤ Top from hqp)
      hFour hProgram H hqH hgH I0 hCount0 rho0 hH0 _ hN hZFNative hω sigma hSame.symm hGraphH
      word Z hColumn
    have heval : RelativeCode.eval (oracle (setJoin (jumpOracle 5 B) Z)) code = oracle X := by
      funext n
      exact Part.eq_some_iff.mpr (hTotal n)
    have hDet := (InsertionFunctional.totalBinary_indexedSet_of_eval _ X code heval).2
    change InsertionFunctional.functionalOutput (jumpOracle 5 B) code Z = X at hDet
    exact ⟨hZmem,hDet.symm ▸ hX,hDet.symm ▸ heval,hDet.symm ▸ hImage⟩
  have hY := hImages (seedSourceReal jc F) (by simp [seedInputs])
  have hG := hImages (seedLeftReal jc F) (by simp [seedInputs])
  have hH := hImages (seedRightReal jc F) (by simp [seedInputs])
  have hYG := hImages (insertSet (seedSourceReal jc F) (seedLeftReal jc F)) (by simp [seedInputs])
  have hYH := hImages (insertSet (seedSourceReal jc F) (seedRightReal jc F)) (by simp [seedInputs])
  obtain ⟨mY,_,eY,iY⟩ := hY
  obtain ⟨mG,_,eG,iG⟩ := hG
  obtain ⟨mH,_,eH,iH⟩ := hH
  obtain ⟨mYG,_,eYG,iYG⟩ := hYG
  obtain ⟨mYH,_,eYH,iYH⟩ := hYH
  have hGuard := InsertionFunctional.exists_forced_meet_of_native_seed
    (nativeIdeal hN hZFNative hω) sigma code (jumpOracle 5 B)
    (seedSourceReal jc F) (seedLeftReal jc F) (seedRightReal jc F)
    (InsertionFunctional.functionalOutput (jumpOracle 5 B) code)
    mY mYG mG mYH mH hTriple eYG eG eYH eH eY iYG iG iYH iH iY
  exact ⟨hN,hZFNative,hω,sigma,hGraph,hOld,hAgree,⟨B,hB,rfl⟩,hBase,hTriple,hImages,hGuard⟩


/-- Construct the actual native five-action seed for the exact fixed selected
program. Source and ordinal retention, later hull, ordinary generic, all five
images under one map, and its finite arithmetic guard are constructed here. -/
theorem SelectedSourceProgram.exists_native_five_action_seed
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi) :
    ∃ (N Graph : ZFSet) (I0 : Order.Ideal ClassicalDegree) (rho0 : I0 ≃o I0)
      (Y G H : Set ℕ),
      (∀ a : I0, (rho0 a).val = pi a.val) ∧
      NativeFiveActionOutcome N Graph I0 rho0 W.B W.code Y G H := by
  classical
  let extra : ℕ → ZFSet → ZFSet → ZFSet := fun _ _ _ => ∅
  let V := freshColumnGroundFunctions (halfColumnHullFunctions realColumnBase extra)
  let U := realDefinitionFunctions (P := conditionSet (columnIndexSet realColumnBase)) V
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
    (candidateTripleGroundFunctions p0 U)
  let pars : Set ZFSet :=
    {columnIndexFunctionGraph W.wholeColumn,realSet W.B,realSet (jumpOracle 5 W.B),
      realSet (setJump ∅),W.beta.toZFSet} ∪ Set.range (fun i => (W.ordinals i).toZFSet)
  have hpars : pars.Countable := by
    apply Set.Countable.union
    · exact Set.Finite.countable (by simp)
    · exact Set.countable_range _
  obtain ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H0,
      hCountK,hRealK,hR,hSeed,hD,hH0,hA,hRetain,hBase,hIndex,hAr,hExtra,hHull,hRest⟩ :=
    exists_canonical_source_program_rehull p0 pi extra ∅ (by simp) ZFSet.isTransitive_empty
      W.oldS W.oldEnum ∅ (fun _ => ∅) pars hpars
  let S := expandedMembershipReduct T
  let Pc : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hPS⟩
  let Ic : S := ⟨⟨columnIndexSet realColumnBase⟩,hIndex⟩
  let Top : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨p0,hpS⟩
  let := movingConditionPreorder e Pc
  let := collapsePreorderOfEq CountK.val.value Q.val.value hQ
  let := movingConditionPreorder e Q
  obtain ⟨hGround,hKR,hNativeR,hNativeSeed,eQ,heQ,hq,hOutcome,I0,hCount0,rho0,
      hI0,hRho0,hH0c,hPersistent0,hAll⟩ := hRest
  obtain ⟨hOld,_,hPars,_,_⟩ := retained_of_sourceProgramRehullParameters
    W.oldEnum ∅ (fun _ => ∅) pars hRetain
  let Nu : S := ⟨W.nu.val,hOld W.nu⟩
  let Gamma : S := ⟨W.graphName.val,hOld W.graphName⟩
  let Tau : S := ⟨W.tau.val,hOld W.tau⟩
  have hNice : SetUniverse.mk W.niceP.val.val ∈ S := hOld (hullConditionElement W.niceP)
  have hProg : SetUniverse.mk W.q.val.val ∈ S := hOld (hullConditionElement W.q)
  let J : S := ⟨⟨columnIndexFunctionGraph W.wholeColumn⟩,hPars _ (by simp [pars])⟩
  let Bs : S := ⟨⟨realSet W.B⟩,hPars _ (by simp [pars])⟩
  let Base5 : S := ⟨⟨realSet (jumpOracle 5 W.B)⟩,hPars _ (by simp [pars])⟩
  let Js : S := ⟨⟨realSet (setJump ∅)⟩,hPars _ (by simp [pars])⟩
  let O : S := ⟨⟨W.beta.toZFSet⟩,hPars _ (by simp [pars])⟩
  let As : Fin W.arity → S := fun i =>
    ⟨⟨(W.ordinals i).toZFSet⟩,hPars _ (by simp [pars])⟩
  let Col : S := ⟨⟨columnName (halfColumn W.wholeColumn false)⟩,
    hOld ⟨_,(W.half_retention false).1⟩⟩
  have hj : ∀ n, SetUniverse.mk (W.wholeColumn n).val ∈ S :=
    elementary_columnIndexFunctionGraph_values_mem hn W.wholeColumn J rfl
  have hNu : Nu.val.value = niceRealName (forcingCCC (columnIndexSet realColumnBase))
      (cohenTop (columnIndexSet realColumnBase)) W.niceP.val Tau.val.value := W.nu_eq
  have hFresh : ∀ n, W.wholeColumn n ∉ protectedSupport Nu.val.value
      (⊤ : Condition (columnIndexSet realColumnBase))
      ((orderEquiv (columnIndexSet realColumnBase)).symm W.niceP.val) := by
    simpa only [Nu,W.nu_eq,SelectedSourceProgram.wholeColumn,niceColumnSupport,
      cohenTop,OrderIso.symm_apply_apply] using W.fresh_whole
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let Prog : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨W.q.val,hProg⟩
  let jc := collapsedColumnEmbedding e Ic W.wholeColumn hj
  let off := twoColumnComplement (halfColumn jc false) (halfColumn jc true)
  let anchor := includeRestricted off (projectCondition off (L Prog))
  have hMc : {x : ZFSet | x ∈ transitiveModelSet e}.Countable := hGround.1
  obtain ⟨F,hAnchor,hgF⟩ := exists_countable_model_generic
    (transitiveModelSet e) (conditionSet (collapseElement e Ic)) hMc anchor
  have hFour : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
      R.val.value Gamma.val.value H0.val.value W.B W.q.val := by
    rw [hR,hH0]
    exact W.forces_four
  have hFourNice : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
      R.val.value Gamma.val.value H0.val.value W.B W.niceP.val := by
    rw [hR,hH0]
    exact W.forces_four_nice
  have hProgram : Forces Set.univ programImageCode
      (programImageNames p0.val W.B (columnName (halfColumn W.wholeColumn false))
        Gamma.val.value W.index) W.q.val := W.forces_program
  have hSeed := exists_native_five_action_seed_of_source_program
    (columnIndexSet realColumnBase) p0 V T e hn hIndex hPS hOS hpS
    RealK R Seed Nu Gamma O hR hSeed W.beta rfl W.ordinals As (fun _ => rfl)
    W.formula W.graph_eq W.niceP.val Tau.val.value hNu W.wholeColumn hj hFresh
    hw H0 Col Bs Base5 Js rfl W.B rfl rfl rfl W.index W.q.val hProg W.program_le_nice
    hFour hProgram hNice W.nice_le_top hFourNice J rfl ∅ hGround hKR hNativeR hNativeSeed
    F hAnchor hgF I0 hCount0 rho0 hH0c
  exact ⟨_,_,I0,rho0,_,_,_,hRho0,hSeed⟩

/-- The finite guard for the same fixed W.code, with no seed or realization
assumption. The native seed in the preceding theorem actually supplies it. -/
theorem SelectedSourceProgram.exists_arithmetic_guard
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi) :
    ∃ p : List Bool, ArithmeticCohen.Forces (jumpOracle 5 W.B)
      ArithmeticCohen.guardedPrincipalMeetFormula (InsertionFunctional.imageIndices W.code) p := by
  obtain ⟨N,Graph,I0,rho0,Y,G,H,hRho0,hSeed⟩ := W.exists_native_five_action_seed
  obtain ⟨hN,hZF,hω,sigma,hGraph,hOld,hAgree,hB,hBaseImage,hTriple,hImages,p,hp,hForce⟩ := hSeed
  exact ⟨p,hForce⟩



end TuringJump.Models.DefinabilityName.CanonicalCollapse
