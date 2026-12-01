module

public import TuringJump.Models.IndexedCohen.ReservoirTransport
public import TuringJump.Models.Insertion.VariableInsertionRawProjectionTable
public import TuringJump.Models.Insertion.VariableInsertionProductTransport
public import TuringJump.Models.Insertion.VariableInsertionActualReal

/-! Independent-source insertion on two retained indexed columns, carrying
all other coordinates through the original ground and full extension. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohenVariableInsertionTransport
open FirstOrder SetForcing SetForcing.DenseSuborder
open IndexedCohen.Coding ReservoirRawColumnEmbedding ReservoirCodedForcing
open AdaptiveInsertionCodedForcing WordPairCohenGroundEmbedding
open IndexedCohenReservoirTransport VariableInsertionRawEmbedding

attribute [local instance] natCohenPreorder triplePreorder pairPreorder rawProductPreorder


variable {R : ZFSet.{0}} [Preorder (CodedCondition R)]

/-- Construct both intermediate numeric generics with the complete context. -/
theorem exists_raw_variable_insertion_context_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M)
    (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ T : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)),
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod tripleSet R) E → ∃ p ∈ T, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ T} ∧
      codedExtension M {p | p ∈ genericFilterSet _ T} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      rightFilter T = rightFilter F ∧ rightFilter G = rightFilter F ∧
      (∀ d, d ∈ T ↔ productEmbedding sourceCodedRawEmbedding d ∈ F) ∧
      (letI := VariableInsertionCodedForcing.sourcePreorder
       ∀ d, productEmbedding VariableInsertionCodedForcing.encodedEmbedding d ∈ G ↔
         productEmbedding VariableInsertionCodedForcing.sourceEmbedding d ∈ T) := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  have hRaw : rawProductSet ∈ M := ZFSetClosure.prod_mem hM hZF hN hN
  have hORaw : forcingOrderTable (P := rawProductSet) ∈ M :=
    productForcingOrderTable_mem_zf hM hZF hN hN hON hON
  have hTriple := tripleSet_mem_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw)
  have hId := WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hTriple
  obtain ⟨T,ht,he,hr,hm⟩ := exists_product_model_generic_same_codedExtension_zf
    sourceCodedRawEmbedding (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding
    hM hZF hw hTriple hRaw hTriple hR
    (VariableInsertionRawProjectionTable.source_projectionTable_mem_zf hM hZF hw) hId
    hORaw (tripleOrderTable_mem_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw)) hOR
    sourceCodedRawEmbedding_dense (fun p => ⟨p,le_rfl⟩) F hg
  obtain ⟨G,hgG,heG,hrG,hmG⟩ := VariableInsertionCodedForcing.exists_context_model_generic_same_codedExtension_zf
    hM hZF hw hR hOR T ht
  refine ⟨T,G,ht,hgG,he,heG,hr,hrG.trans hr,?_,hmG⟩
  intro d
  simpa [productEmbedding] using hm d


/-- Construct the intermediate generic filters, preserving the full extension
and the trace at each embedding. -/
theorem exists_indexed_variable_insertion_pipeline_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    let R := restrictedConditionSet (twoColumnComplement j₀ j₁)
    ∃ A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
    ∃ T : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)),
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
    ∃ B : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ A ↔ p ∈ F) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ A, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod tripleSet R) E → ∃ p ∈ T, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ B, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H =
        restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      rightFilter A = restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      rightFilter T = rightFilter A ∧ rightFilter G = rightFilter A ∧
      rightFilter B = rightFilter G ∧
      (∀ d, d ∈ T ↔ productEmbedding sourceCodedRawEmbedding d ∈ A) ∧
      (letI := VariableInsertionCodedForcing.sourcePreorder
       ∀ d, productEmbedding VariableInsertionCodedForcing.encodedEmbedding d ∈ G ↔
         productEmbedding VariableInsertionCodedForcing.sourceEmbedding d ∈ T) ∧
      (∀ d, productEmbedding pairCodedRawEmbedding d ∈ B ↔ d ∈ G) ∧
      (∀ p, p ∈ H ↔ fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ B) := by
  dsimp only
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hOR := twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  obtain ⟨A,hmA,hgA,heA,hrA⟩ := exists_fullTwoColumnFactor_same_codedExtension_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ F hg
  obtain ⟨T,G,hgT,hgG,heT,heG,hrT,hrG,hmT,hmG⟩ :=
    exists_raw_variable_insertion_context_zf hM hZF hw hR hOR A hgA
  obtain ⟨B,hgB,heB,hrB,hmB⟩ := exists_pair_raw_context_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) hR hOR G hgG
  obtain ⟨H,hgH,heH,hrH,hmH⟩ := exists_indexed_of_raw_context_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ B hgB
  exact ⟨A,T,G,B,H,hmA,hgA,hgT,hgG,hgB,hgH,
    heA.trans (heT.trans (heG.trans (heB.trans heH))),
    heA.trans (heT.trans heG),hrH.trans (hrB.trans (hrG.trans hrA)),
    hrA,hrT,hrG,hrB,hmT,hmG,hmB,hmH⟩


/-- The raw source cofinality is derived from the actual ordinary generic. -/
theorem source_raw_sourceCofinal_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M)
    (A : Order.PFilter (CodedCondition rawProductSet))
    (hg : ∀ E ∈ M, CodedDense rawProductSet E → ∃ p ∈ A, p.val ∈ E) :
    SourceCofinal sourceCodedRawEmbedding A := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  exact sourceCofinal_of_model_generic_zf hM hZF sourceCodedRawEmbedding
    sourceCodedRawEmbedding_dense (ZFSetClosure.prod_mem hM hZF hN hN)
    (tripleSet_mem_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw))
    (productForcingOrderTable_mem_zf hM hZF hN hN hON hON)
    (VariableInsertionRawProjectionTable.source_projectionTable_mem_zf hM hZF hw) A hg

/-- Cofinality of the aligned source is also constructed, never assumed. -/
theorem insertion_sourceCofinal_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M)
    (T : Order.PFilter (CodedCondition tripleSet))
    (hg : ∀ E ∈ M, CodedDense tripleSet E → ∃ p ∈ T, p.val ∈ E) :
    letI := VariableInsertionCodedForcing.sourcePreorder
    SourceCofinal VariableInsertionCodedForcing.sourceEmbedding T := by
  let := VariableInsertionCodedForcing.sourcePreorder
  have hi : projectionTable VariableInsertionCodedForcing.sourceEmbedding ∈ M := by
    rw [VariableInsertionCodedForcing.projectionTable_sourceEmbedding]
    exact VariableInsertionCodedForcing.sourceGraph_mem_zf hM hZF hw
  exact sourceCofinal_of_model_generic_zf hM hZF VariableInsertionCodedForcing.sourceEmbedding
    VariableInsertionCodedForcing.sourceEmbedding_dense
    (tripleSet_mem_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw))
    (VariableInsertionCodedForcing.sourceSet_mem_zf hM hZF hw)
    (tripleOrderTable_mem_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw)) hi T hg

/-- Actual context traces identify the first pair real with insertion of the
original raw source and original raw mask stream, both variable coordinates. -/
theorem firstReal_context_eq_insert_original_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hR : R ∈ M)
    (A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (T : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)))
    (G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hgA : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ A, p.val ∈ E)
    (hgT : ∀ E ∈ M, CodedDense (ZFSet.prod tripleSet R) E → ∃ p ∈ T, p.val ∈ E)
    (hmT : ∀ d, d ∈ T ↔ productEmbedding sourceCodedRawEmbedding d ∈ A)
    (hmG : letI := VariableInsertionCodedForcing.sourcePreorder
      ∀ d, productEmbedding VariableInsertionCodedForcing.encodedEmbedding d ∈ G ↔
        productEmbedding VariableInsertionCodedForcing.sourceEmbedding d ∈ T) :
    AdaptiveInsertionFilterReals.firstReal (leftFilter G) =
      CohenInsertion.insertSet
        (IndexedCohenAdaptiveReal.rawNatReal (leftFilter (leftFilter A)))
        (IndexedCohenAdaptiveReal.rawNatReal (rightFilter (leftFilter A))) := by
  let := VariableInsertionCodedForcing.sourcePreorder
  have hgTL := leftFilter_model_generic_zf hM hZF hR T hgT
  have ht : ∀ d,
      productEmbedding (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding d ∈ T ↔
        productEmbedding sourceCodedRawEmbedding d ∈ A := by
    intro d
    simpa [productEmbedding] using hmT d
  have htrace := left_trace_of_product_trace sourceCodedRawEmbedding
    (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding A T ht
  have hraw := raw_source_reals_eq_of_cofinal_trace (leftFilter A) (leftFilter T)
    (source_raw_sourceCofinal_zf hM hZF hw (leftFilter A)
      (leftFilter_model_generic_zf hM hZF hR A hgA))
    (fun d => (htrace d).symm)
  rw [← hraw.1,← hraw.2]
  apply VariableInsertionFilterReals.firstReal_eq_insertSet_of_matching
    VariableInsertionCodedForcing.sourceEmbedding VariableInsertionCodedForcing.encodedEmbedding
    VariableInsertionActualReal.sourceConstraint_aligned VariableInsertionActualReal.encoded_first_word
    (leftFilter T) (leftFilter G) (insertion_sourceCofinal_zf hM hZF hw _ hgTL)
    (left_trace_of_product_trace _ _ T G hmG)
  intro N
  have hLevel : TripleWordGenericLevels.levelSet N ∈ M :=
    VariableInsertionCodedForcing.primrec_realSet_mem_zf hM hZF hw _ (TripleWordGenericLevels.primrec_levelCode N)
  obtain ⟨p,hp,hpN⟩ := hgTL _ hLevel (TripleWordGenericLevels.levelSet_dense N)
  exact ⟨p,hp,((TripleWordGenericLevels.mem_levelSet_iff N p).mp hpN).1⟩

open IndexedCohenAdaptiveReal AdaptiveInsertionFilterReals in
/-- Full indexed independent-source insertion in the same original model and
full extension. The entire off-both filter is unchanged. The source real and
mask stream are both read from the original indexed generic; neither is an
old ground real. The conclusion includes the numeric pair and its two output reals. No program or prefix restoration is asserted. -/
theorem exists_indexed_variable_insertion_context_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (jY jG : ℕ ↪ I) (hd : ColumnsDisjoint jY jG)
    (hY : columnIndexFunctionGraph jY ∈ M) (hG : columnIndexFunctionGraph jG ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet
      (restrictedConditionSet (twoColumnComplement jY jG)))),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet
        (restrictedConditionSet (twoColumnComplement jY jG))) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      restrictedPFilter (twoColumnComplement jY jG) H =
        restrictedPFilter (twoColumnComplement jY jG) F ∧
      rightFilter G = restrictedPFilter (twoColumnComplement jY jG) F ∧
      indexedColumnReal jY H =
        CohenInsertion.insertSet (indexedColumnReal jY F) (indexedColumnReal jG F) ∧
      indexedColumnReal jG H = secondReal (leftFilter G) ∧
      firstReal (leftFilter G) =
        CohenInsertion.insertSet (indexedColumnReal jY F) (indexedColumnReal jG F) := by
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP jY jG hY hG
  obtain ⟨A,T,G,B,H,hmA,hgA,hgT,hgG,hgB,hgH,heH,heG,hrH,hrA,hrT,hrG,hrB,hmT,hmG,hmB,hmH⟩ :=
    exists_indexed_variable_insertion_pipeline_zf hM hZF hw hI hP hO jY jG hd hY hG F hg
  have hInsert : firstReal (leftFilter G) =
      CohenInsertion.insertSet (indexedColumnReal jY F) (indexedColumnReal jG F) := by
    rw [firstReal_context_eq_insert_original_zf hM hZF hw hR A T G hgA hgT hmT hmG,
      rawFirstReal_full_factor jY jG hd F A hmA,
      rawSecondReal_full_factor jY jG hd F A hmA]
  have hTrace := left_trace_of_product_trace
    (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding pairCodedRawEmbedding G B
    (by intro d; simpa [productEmbedding] using hmB d)
  have hCof := pair_raw_sourceCofinal_zf hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) (leftFilter B)
    (leftFilter_model_generic_zf hM hZF hR B hgB)
  have hReals := ReservoirActualReals.raw_pair_reals_eq_of_cofinal_trace
    (leftFilter B) (leftFilter G) hCof hTrace
  have hSource : ∀ p, fullTwoColumnFactorOrderIso jY jG hd p ∈ B ↔ p ∈ H :=
    fun p => (hmH p).symm
  refine ⟨H,G,hgH,hgG,heH,heG,hrH,hrG.trans hrA,?_,?_,hInsert⟩
  · rw [← rawFirstReal_full_factor jY jG hd H B hSource,hReals.1,hInsert]
  · rw [← rawSecondReal_full_factor jY jG hd H B hSource,hReals.2]

open IndexedCohenAdaptiveReal in
/-- A compact endpoint for arbitrary ordinary indexed generics and arbitrary
retained disjoint columns, including proper columns of a larger fiber. -/
theorem exists_indexed_variable_insertion_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (jY jG : ℕ ↪ I) (hd : ColumnsDisjoint jY jG)
    (hY : columnIndexFunctionGraph jY ∈ M) (hG : columnIndexFunctionGraph jG ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement jY jG) H =
        restrictedPFilter (twoColumnComplement jY jG) F ∧
      indexedColumnReal jY H =
        CohenInsertion.insertSet (indexedColumnReal jY F) (indexedColumnReal jG F) := by
  obtain ⟨H,G,hgH,_,heH,_,hrH,_,hfirst,_,_⟩ :=
    exists_indexed_variable_insertion_context_zf hM hZF hw hI hP hO jY jG hd hY hG F hg
  exact ⟨H,hgH,heH,hrH,hfirst⟩

end TuringJump.Models.IndexedCohenVariableInsertionTransport
