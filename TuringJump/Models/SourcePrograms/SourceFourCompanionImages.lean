module

public import TuringJump.Models.SourcePrograms.SourceInsertionProgramImage
public import TuringJump.Models.IndexedCohen.PrefixSwapTransport
public import TuringJump.Coding.GenericPrograms.ArithmeticCylinder

/-! Four actual companion images under one original native automorphism. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing
open CohenProgramImageForcing ZFNativeDegreeIdeal IndexedCohenAdaptiveReal

/-- A concrete total binary witness determines the canonical output set. -/
theorem fixed_functionalOutput_of_binary_output (A Z X : Set ℕ) (c : RelativeCode)
    (h : ∀ n, characteristic X n ∈ RelativeCode.eval (oracle (setJoin A Z)) c n) :
    RelativeCode.eval (oracle (setJoin A Z)) c = oracle (Coding.InsertionFunctional.functionalOutput A c Z) ∧
      Coding.InsertionFunctional.functionalOutput A c Z = X := by
  have he : RelativeCode.eval (oracle (setJoin A Z)) c = oracle X := by
    funext n
    exact Part.eq_some_iff.mpr (h n)
  have hx : Coding.InsertionFunctional.functionalOutput A c Z = X := by
    ext n
    change 1 ∈ RelativeCode.evalNat (oracle (setJoin A Z)) (Encodable.encode c) n ↔ n ∈ X
    simp only [RelativeCode.evalNat,RelativeCode.ofNat_encode,he,oracle,Part.mem_some_iff]
    classical
    simp [characteristic]
  exact ⟨hx.symm ▸ he,hx⟩

/-- Deterministic one-point image, relative to an already constructed same map. -/
def FixedNativeProgramImage (N : ZFSet) (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw)
    (B : Set ℕ) (c : RelativeCode) (Z : Set ℕ) : Prop :=
  ∃ hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN hZF hw,
    realSet (Coding.InsertionFunctional.functionalOutput (TuringJump.Coding.jumpOracle 5 B) c Z) ∈ N ∧
    RelativeCode.eval (oracle (setJoin (TuringJump.Coding.jumpOracle 5 B) Z)) c =
      oracle (Coding.InsertionFunctional.functionalOutput (TuringJump.Coding.jumpOracle 5 B) c Z) ∧
    ClassicalDegree.ofSet (Coding.InsertionFunctional.functionalOutput (TuringJump.Coding.jumpOracle 5 B) c Z) =
      (sigma ⟨ClassicalDegree.ofSet Z,hZ⟩).val

/-- Extract a point law from the actually constructed output package, using
whole graph uniqueness to identify its map with the one original map. -/
theorem fixedNativeProgramImage_of_outcome
    {N H : ZFSet} (hN : N.IsTransitive)
    (hZF : membershipSetStructure N ⊨ membershipZFTheory) (hw : omega.value ∈ N)
    (sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw)
    (hGraph : ∀ z, z ∈ H ↔ ∃ a : nativeIdeal hN hZF hw,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val) (SetDegreeObjects.degreeObject (sigma a).val) = z)
    (I0 : Order.Ideal ClassicalDegree) (rho0 : I0 ≃o I0) (B Z : Set ℕ) (c : RelativeCode)
    (h : SourceInsertionImageOutcome N H I0 rho0 B Z c) :
    FixedNativeProgramImage N hN hZF hw sigma B c Z := by
  obtain ⟨hN',hZF',hw',tau,hTau,_,_,_,_,hZ,X,hXN,hOutput,hImage⟩ := h
  have hZ' : ClassicalDegree.ofSet Z ∈ nativeIdeal hN hZF hw := hZ
  have hFixed := NativeAutomorphism.image_eq_of_same_degree_graph sigma tau H hGraph hTau
    ⟨ClassicalDegree.ofSet Z,hZ'⟩ ⟨ClassicalDegree.ofSet Z,hZ⟩ rfl
  obtain ⟨he,hx⟩ := fixed_functionalOutput_of_binary_output _ _ _ _ hOutput
  exact ⟨hZ',hx.symm ▸ hXN,he,(congrArg ClassicalDegree.ofSet hx).trans (hImage.trans hFixed.symm)⟩

/-- Output only: all four actual point laws use one native automorphism and
one fixed source-prefix-adjusted code. -/
def SourceFourCompanionOutcome (N H : ZFSet)
    (I0 : Order.Ideal ClassicalDegree) (rho0 : I0 ≃o I0)
    (B Y G0 G1 : Set ℕ) (c : RelativeCode) : Prop :=
  ∃ hN : N.IsTransitive, ∃ hZF : membershipSetStructure N ⊨ membershipZFTheory,
  ∃ hw : omega.value ∈ N,
  ∃ sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw,
    (∀ z, z ∈ H ↔ ∃ a : nativeIdeal hN hZF hw,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val) (SetDegreeObjects.degreeObject (sigma a).val) = z) ∧
    ∃ hOld : I0 ≤ nativeIdeal hN hZF hw,
      (∀ a : I0, (sigma ⟨a.val,hOld a.property⟩).val = (rho0 a).val) ∧
      ∃ hB : ClassicalDegree.ofSet B ∈ nativeIdeal hN hZF hw,
        (sigma ⟨ClassicalDegree.ofSet B,hB⟩).val = ClassicalDegree.jump ⊥ ∧
        ∀ Z : Set ℕ,
          Z = G0 ∨ Z = G1 ∨ Z = CohenInsertion.insertSet Y G0 ∨ Z = CohenInsertion.insertSet Y G1 →
          FixedNativeProgramImage N hN hZF hw sigma B c Z

theorem source_four_companion_images_of_complement_anchor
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
      (Y : Set ℕ) (J Ys : expandedMembershipReduct T)
      (_hJ : J.val.value = columnIndexFunctionGraph j) (_hYs : Ys.val.value = realSet Y),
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
      SourceFourCompanionOutcome
        (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F})
        (codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma)) I0 rho0 B Y
        (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn (collapsedColumnEmbedding e Ic j hj) false) F)
        (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn (collapsedColumnEmbedding e Ic j hj) true) F)
        (Coding.BinaryGeneric.prependFunctionalCode (chosenSourceColumnPrefix (halfColumn j false) q0)
          (RelativeCode.ofNat index)) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO k a As hAs phi hGamma
    niceP tau hNu j hj hFresh hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hQNice
    hFour hProgram hNice hNiceTop hFourNice Y J Ys hJ hYs Old hGround hKR hNativeR hNativeSeed F hqF hgF
    I0 hCount0 rho0 hH0
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Q : HullCondition S (conditionSet K) := ⟨q0,hq⟩
  let Nice : HullCondition S (conditionSet K) := ⟨niceP,hNice⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let M := transitiveModelSet e
  let jc := collapsedColumnEmbedding e Ic j hj
  let off := twoColumnComplement (halfColumn jc false) (halfColumn jc true)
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
  have hYM : realSet Y ∈ M := by
    have hY := (modelCollapse_internalReal e hn ⟨Ys,hYs.symm ▸ realSet_subset_omega Y⟩).trans hYs
    exact hY ▸ (collapseElementEquiv e Ys).property
  have hJM : columnIndexFunctionGraph jc ∈ M := by
    rw [← collapseElement_columnIndexFunctionGraph e Ic j hj hn J hJ]
    exact (collapseElementEquiv e J).property
  have h₀ := halfColumn_indexGraph_mem_zf hM hZF hwM (collapseElementEquiv e Ic).property jc hJM false
  have h₁ := halfColumn_indexGraph_mem_zf hM hZF hwM (collapseElementEquiv e Ic).property jc hJM true
  have ha := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j false)
    (fun n => hj (2*n)) Q
  have hb := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j true)
    (fun n => hj (2*n+1)) Q
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at ha
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj true] at hb
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  have hTopF : L Top ∈ F := F.mem_of_le (L.monotone (show Nice ≤ Top from hNiceTop)) hNiceF
  obtain ⟨hN,hNZF,hω,hB,hDef,sigma,hGraph,hOld,hAgree,hBase⟩ :=
    exists_native_map_of_source_four K p0 extra T e hn hw hI hP hOS hp0 Old hGround
      R Gamma H0 Bs Js B hBs hJs Nice hNiceTop hFourNice F hNiceF hgF I0 hCount0 rho0 hH0
  let N := codedExtension M {q | q ∈ genericFilterSet _ F}
  let Graph := codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma)
  let G0 := indexedColumnReal (halfColumn jc false) F
  let G1 := indexedColumnReal (halfColumn jc true) F
  let word := chosenSourceColumnPrefix (halfColumn j false) q0
  let c := Coding.BinaryGeneric.prependFunctionalCode word (RelativeCode.ofNat index)
  have hPoint (swap : Bool) : FixedNativeProgramImage N hN hNZF hω sigma B c (if swap then G1 else G0) := by
    obtain ⟨H,hgH,hqH,hSame,hRest,hValue,hSecond,hColValue⟩ :=
      IndexedCohenPrefixSwapTransport.exists_indexed_prefix_swap_through_complement_zf (I := collapseElement e Ic)
        hM hZF hwM (collapseElementEquiv e Ic).property hPM hOM
        (halfColumn jc false) (halfColumn jc true) (columnsDisjoint_halfColumn jc) h₀ h₁ swap
        word (chosenSourceColumnPrefix (halfColumn j true) q0) F hgF (L Q) hqF ha hb
    have hTopH : L Top ∈ H := H.mem_of_le (L.monotone (show Q ≤ Top from hqp)) hqH
    have hGraphEq := canonical_source_graph_value_eq_of_fresh_halfColumns K p0 extra T e hn hI hP
      hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
      Old hGround hKR hNativeR hNativeSeed F H hTopF hTopH hgF hgH hRest.symm hSame
    have hGraphH : ∀ z, z ∈ codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Gamma) ↔
        ∃ a : nativeIdeal hN hNZF hω,
          ZFSet.pair (SetDegreeObjects.degreeObject a.val) (SetDegreeObjects.degreeObject (sigma a).val) = z := by
      rw [← hGraphEq]
      exact hGraph
    have hLabels : {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) H} =
        CodedCondition.val '' (H : Set (CodedCondition (conditionSet (collapseElement e Ic)))) := by
      ext z
      simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image]
      rfl
    obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
    have hCollapse := collapseElement_columnName e hn hcheck huncheck Ic (halfColumn j false)
      (fun n => hj (2*n)) Col hCol
    rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at hCollapse
    have hColumn : codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Col) =
        realSet (Coding.BinaryGeneric.prependSet word (if swap then G1 else G0)) := by
      rw [hLabels,hCollapse]
      exact hColValue
    obtain ⟨hZ,X,hXN,hOutput,hImage⟩ := exists_inserted_program_image_of_represented_generic
      K p0 extra T e hn hw hI hP hOS hp0 Old hGround (halfColumn j false) (fun n => hj (2*n))
      R Gamma H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index Q (show Q ≤ Top from hqp) hFour hProgram
      H hqH hgH I0 hCount0 rho0 hH0 N hN hNZF hω sigma hSame.symm hGraphH
      word (if swap then G1 else G0) hColumn
    obtain ⟨he,hx⟩ := fixed_functionalOutput_of_binary_output _ _ _ _ hOutput
    exact ⟨hZ,hx.symm ▸ hXN,he,(congrArg ClassicalDegree.ofSet hx).trans hImage⟩

  have hInsert0 := source_insertion_image_of_complement_anchor K p0 extra T e hn hI hP hOS hp0
    RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
    hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hQNice hFour hProgram
    hNice hNiceTop hFourNice Y J Ys hJ hYs Old hGround hKR hNativeR hNativeSeed F hqF hgF I0 hCount0 rho0 hH0
  have hImage0 := fixedNativeProgramImage_of_outcome hN hNZF hω sigma hGraph I0 rho0 B _ c hInsert0
  obtain ⟨Fswap,hgSwap,hNSwap,hRestSwap,hFirstSwap,hSecondSwap,_⟩ :=
    IndexedCohenPrefixSwapTransport.exists_indexed_prefix_swap_zf (I := collapseElement e Ic)
      hM hZF hwM (collapseElementEquiv e Ic).property hPM hOM
      (halfColumn jc false) (halfColumn jc true) (columnsDisjoint_halfColumn jc) h₀ h₁ true [] [] F hgF
  have hG1 : indexedColumnReal (halfColumn jc false) Fswap = G1 := by
    simpa [Coding.BinaryGeneric.prependSet,setReal,G1] using hFirstSwap
  have hOffSwap : includeRestricted off (projectCondition off (L Q)) ∈ Fswap := by
    change projectCondition off (L Q) ∈ restrictedPFilter off Fswap
    rw [hRestSwap]
    exact hqF
  have hNiceSwap : L Nice ∈ Fswap := Fswap.mem_of_le hOffNice hOffSwap
  have hTopSwap : L Top ∈ Fswap := Fswap.mem_of_le (L.monotone (show Nice ≤ Top from hNiceTop)) hNiceSwap
  have hGraphSwap := canonical_source_graph_value_eq_of_fresh_halfColumns K p0 extra T e hn hI hP
    hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
    Old hGround hKR hNativeR hNativeSeed F Fswap hTopF hTopSwap hgF hgSwap hRestSwap.symm hNSwap
  have hInsert1 := source_insertion_image_of_complement_anchor K p0 extra T e hn hI hP hOS hp0
    RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
    hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hQNice hFour hProgram
    hNice hNiceTop hFourNice Y J Ys hJ hYs Old hGround hKR hNativeR hNativeSeed Fswap hOffSwap hgSwap I0 hCount0 rho0 hH0
  rw [← hNSwap,← hGraphSwap,hG1] at hInsert1
  have hImage1 := fixedNativeProgramImage_of_outcome hN hNZF hω sigma hGraph I0 rho0 B _ c hInsert1
  refine ⟨hN,hNZF,hω,sigma,hGraph,hOld,hAgree,⟨B,hB,rfl⟩,hBase,?_⟩
  intro Z hZ
  rcases hZ with rfl | rfl | rfl | rfl
  · exact hPoint false
  · exact hPoint true
  · exact hImage0
  · exact hImage1

end TuringJump.Models.DefinabilityName.CanonicalCollapse
