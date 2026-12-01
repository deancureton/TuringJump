module

public import TuringJump.Models.IndexedCohen.ReservoirPrefixTransport
public import TuringJump.Models.IndexedCohen.SwapTransport

/-! Actual direct prefix and swapped-prefix companions. No insertion is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohenPrefixSwapTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding WordPairCohenGroundEmbedding
open ReservoirRawColumnEmbedding AdaptiveInsertionCodedForcing AdaptiveInsertionFilterReals
open IndexedCohenAdaptiveReal IndexedCohenReservoirTransport CohenPrefixConeTransport
attribute [local instance] natCohenPreorder pairPreorder rawProductPreorder

private theorem emptyReal_mem {M : ZFSet} (hM : M.IsTransitive) (hw : omega.value ∈ M) :
    realSet (∅ : Set ℕ) ∈ M := by
  have h0 : (finiteOrdinal 0).value ∈ M := hM _ hw ((finiteOrdinal_mem_omega 0))
  have he : realSet (∅ : Set ℕ) = (finiteOrdinal 0).value := by
    ext z
    simp [realSet,finiteOrdinal]
  exact he.symm ▸ h0

/-- The actual raw→independent word-pair dense transport, retaining all aux. -/
theorem exists_raw_pair_context_zf {M R : ZFSet} [Preorder (CodedCondition R)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      rightFilter G = rightFilter F ∧
      (∀ d, productEmbedding pairCodedRawEmbedding d ∈ F ↔ d ∈ G) := by
  have hX := emptyReal_mem hM hw
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  have hRaw := ZFSetClosure.prod_mem hM hZF hN hN
  have hORaw := productForcingOrderTable_mem_zf hM hZF hN hN hON hON
  have hPair := AdaptiveCohenGroundTables.pairSet_mem hM hZF hw ∅ hX
  have hOPair := AdaptiveCohenGroundTables.pairOrderTable_mem hM hZF hw ∅ hX
  obtain ⟨G,hgG,hN,hRest,hTrace⟩ := exists_product_model_generic_same_codedExtension_zf
    pairCodedRawEmbedding (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding
    hM hZF hw hPair hRaw hPair hR
    (ReservoirRawProjectionTable.pair_projectionTable_mem_zf hM hZF hw)
    (WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hPair)
    hORaw hOPair hOR pairCodedRawEmbedding_dense (fun p => ⟨p,le_rfl⟩) F hg
  refine ⟨G,hgG,hN,hRest,?_⟩
  intro d
  simpa [productEmbedding] using (hTrace d).symm

/-- Direct both-column prefix transport, with actual finite-cylinder witnesses\non every untouched factor condition. -/
theorem exists_raw_prefix_context_zf {M R : ZFSet} [Preorder (CodedCondition R)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ B : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ B, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ B} ∧
      rightFilter B = rightFilter F ∧
      rawNatReal (leftFilter (leftFilter B)) = Coding.BinaryGeneric.prependSet a (rawNatReal (leftFilter (leftFilter F))) ∧
      rawNatReal (rightFilter (leftFilter B)) = Coding.BinaryGeneric.prependSet b (rawNatReal (rightFilter (leftFilter F))) ∧
      (∀ r ∈ rightFilter F, productCondition (pairCodedRawEmbedding (prefixPoint a b)) r ∈ B) := by
  have hX := emptyReal_mem hM hw
  obtain ⟨G,hgG,heG,hrG,hmG⟩ := exists_raw_pair_context_zf hM hZF hw hR hOR F hg
  obtain ⟨K,hgK,heK,hrK,hfirst,hsecond,hPrefix⟩ :=
    exists_product_prefix_generic_same_extension_zf hM hZF hw hR hOR a b G hgG
  obtain ⟨B,hgB,heB,hrB,hmB⟩ := exists_pair_raw_context_zf hM hZF hw ∅ hX hR hOR K hgK
  have hTraceF := left_trace_of_product_trace pairCodedRawEmbedding
    (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding F G
    (by intro d; simpa [productEmbedding] using (hmG d).symm)
  have hTraceB := left_trace_of_product_trace
    (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding pairCodedRawEmbedding K B
    (by intro d; simpa [productEmbedding] using hmB d)
  have hCofF := pair_raw_sourceCofinal_zf hM hZF hw ∅ hX (leftFilter F)
    (leftFilter_model_generic_zf hM hZF hR F hg)
  have hCofB := pair_raw_sourceCofinal_zf hM hZF hw ∅ hX (leftFilter B)
    (leftFilter_model_generic_zf hM hZF hR B hgB)
  have hRF := ReservoirActualReals.raw_pair_reals_eq_of_cofinal_trace (leftFilter F) (leftFilter G) hCofF (fun d => (hTraceF d).symm)
  have hRB := ReservoirActualReals.raw_pair_reals_eq_of_cofinal_trace (leftFilter B) (leftFilter K) hCofB hTraceB
  refine ⟨B,hgB,heG.trans (heK.trans heB),hrB.trans (hrK.trans hrG),?_,?_,?_⟩
  · rw [hRB.1,hfirst,← hRF.1]
  · rw [hRB.2,hsecond,← hRF.2]
  · intro r hr
    have h := (hmB (productCondition (prefixPoint a b) r)).mpr (hPrefix r (hrG.symm ▸ hr))
    simpa only [productEmbedding_productCondition] using h

/-- Optional actual interchange before any prefix is absorbed. -/
private theorem exists_raw_optional_swap_zf {M R : ZFSet} [Preorder (CodedCondition R)]
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (swap : Bool) (F : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      rightFilter G = rightFilter F ∧
      rawNatReal (leftFilter (leftFilter G)) =
        (if swap then rawNatReal (rightFilter (leftFilter F)) else rawNatReal (leftFilter (leftFilter F))) ∧
      rawNatReal (rightFilter (leftFilter G)) =
        (if swap then rawNatReal (leftFilter (leftFilter F)) else rawNatReal (rightFilter (leftFilter F))) := by
  cases swap with
  | false => exact ⟨F,hg,rfl,rfl,rfl,rfl⟩
  | true =>
    obtain ⟨G,hgG,hN,hRest,_,hfirst,hsecond⟩ :=
      TwoColumnSwapTransport.exists_raw_swap_model_generic_same_extension_zf hM hZF hw hR hOR F hg
    exact ⟨G,hgG,hN,hRest,hfirst,hsecond⟩

/-- Actual direct companions, optionally interchanging the two input columns.
The original q need only agree with the untouched complement filter; its two
column projections are handled by the fixed original prefixes. -/
theorem exists_indexed_prefix_swap_zf {M I : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (swap : Bool) (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H = restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      indexedColumnReal j₀ H = Coding.BinaryGeneric.prependSet a
        (if swap then indexedColumnReal j₁ F else indexedColumnReal j₀ F) ∧
      indexedColumnReal j₁ H = Coding.BinaryGeneric.prependSet b
        (if swap then indexedColumnReal j₀ F else indexedColumnReal j₁ F) ∧
      (∀ q, projectCondition (twoColumnComplement j₀ j₁) q ∈ restrictedPFilter (twoColumnComplement j₀ j₁) F →
        initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q) →
        initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q) → q ∈ H) := by
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hOR := twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  obtain ⟨A,hmA,hgA,heA,hrA⟩ := exists_fullTwoColumnFactor_same_codedExtension_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ F hg
  obtain ⟨C,hgC,heC,hrC,hfirstC,hsecondC⟩ :=
    exists_raw_optional_swap_zf hM hZF hw hR hOR swap A hgA
  obtain ⟨B,hgB,heB,hrB,hfirstB,hsecondB,hPrefix⟩ :=
    exists_raw_prefix_context_zf hM hZF hw hR hOR a b C hgC
  obtain ⟨H,hgH,heH,hrH,hmH⟩ := exists_indexed_of_raw_context_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ B hgB
  have hmH' : ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ B ↔ p ∈ H := fun p => (hmH p).symm
  have hLeftA := rawFirstReal_full_factor j₀ j₁ hd F A hmA
  have hRightA := rawSecondReal_full_factor j₀ j₁ hd F A hmA
  refine ⟨H,hgH,heA.trans (heC.trans (heB.trans heH)),hrH.trans (hrB.trans (hrC.trans hrA)),?_,?_,?_⟩
  · rw [← rawFirstReal_full_factor j₀ j₁ hd H B hmH',hfirstB,hfirstC,hLeftA,hRightA]
  · rw [← rawSecondReal_full_factor j₀ j₁ hd H B hmH',hsecondB,hsecondC,hLeftA,hRightA]
  · intro q hq ha hb
    have hle := prefix_raw_le_factor j₀ j₁ hd a b q ha hb
    let r := (productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd q)).2
    have hr : r ∈ rightFilter C := by
      rw [hrC,hrA]
      simpa only [r,fullTwoColumnFactor_right] using hq
    have hp := hPrefix r hr
    apply (hmH q).mpr
    apply Order.PFilter.mem_of_le (x := productCondition (pairCodedRawEmbedding (prefixPoint a b)) r) _ hp
    rw [← productCondition_equiv (fullTwoColumnFactorOrderIso j₀ j₁ hd q),productCondition_le_iff]
    exact ⟨hle,le_rfl⟩

/-- The target generic contains q when its unchanged complement and fixed
source-prefix bounds satisfy the stated conditions. -/
theorem exists_indexed_prefix_swap_through_complement_zf {M I : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (swap : Bool) (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement j₀ j₁) q ∈ restrictedPFilter (twoColumnComplement j₀ j₁) F)
    (ha : initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q))
    (hb : initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q)) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧ q ∈ H ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H = restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      indexedColumnReal j₀ H = Coding.BinaryGeneric.prependSet a
        (if swap then indexedColumnReal j₁ F else indexedColumnReal j₀ F) ∧
      indexedColumnReal j₁ H = Coding.BinaryGeneric.prependSet b
        (if swap then indexedColumnReal j₀ F else indexedColumnReal j₁ F) ∧
      codedNameEval (CodedCondition.val '' (H : Set (CodedCondition (conditionSet I)))) (columnName j₀) =
        realSet (Coding.BinaryGeneric.prependSet a
          (if swap then indexedColumnReal j₁ F else indexedColumnReal j₀ F)) := by
  obtain ⟨H,hgH,hN,hRest,hFirst,hSecond,hThrough⟩ :=
    exists_indexed_prefix_swap_zf hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ swap a b F hg
  refine ⟨H,hgH,hThrough q hq ha hb,hN,hRest,hFirst,hSecond,?_⟩
  rw [eval_columnName_eq_realSet_indexedColumnReal,hFirst]

end TuringJump.Models.IndexedCohenPrefixSwapTransport
