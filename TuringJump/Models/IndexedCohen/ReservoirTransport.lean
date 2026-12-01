module

public import TuringJump.Models.IndexedCohen.TwoColumnFactorization
public import TuringJump.Models.Reservoir.RawProjectionTable
public import TuringJump.Models.Reservoir.ProductTransport
public import TuringJump.Models.Cohen.PrefixConeTransport
public import TuringJump.Models.Reservoir.ActualReals

/-! Actual reservoir re-presentation with the full untouched context. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohenReservoirTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen.Coding ReservoirRawColumnEmbedding ReservoirCodedForcing
open AdaptiveInsertionCodedForcing WordPairCohenGroundEmbedding

attribute [local instance] natCohenPreorder triplePreorder pairPreorder rawProductPreorder

variable {R : ZFSet.{0}} [Preorder (CodedCondition R)]

/-- A literal product common trace induces the corresponding entire left
common trace; the context witness is retained in both directions. -/
theorem left_trace_of_product_trace {D P Q : ZFSet.{0}}
    [Preorder (CodedCondition D)] [Preorder (CodedCondition P)]
    [Preorder (CodedCondition Q)]
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P R)))
    (G : Order.PFilter (CodedCondition (ZFSet.prod Q R)))
    (hm : ∀ d, productEmbedding j d ∈ G ↔ productEmbedding i d ∈ F) :
    ∀ d, j d ∈ leftFilter G ↔ i d ∈ leftFilter F := by
  intro d
  simp only [mem_leftFilter]
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨r,?_⟩
    have h := (hm (productCondition d r)).mp
    simpa only [productEmbedding_productCondition] using h (by simpa using hr)
  · rintro ⟨r,hr⟩
    refine ⟨r,?_⟩
    have h := (hm (productCondition d r)).mpr
    simpa only [productEmbedding_productCondition] using h (by simpa using hr)

/-- Product cofinality supplies actual left-factor cofinality. -/
theorem left_sourceCofinal_of_product {D P : ZFSet.{0}}
    [Preorder (CodedCondition D)] [Preorder (CodedCondition P)]
    (i : CodedCondition D ↪o CodedCondition P)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P R)))
    (hc : SourceCofinal (productEmbedding i) F) : SourceCofinal i (leftFilter F) := by
  intro p hp
  obtain ⟨r,hr⟩ := hp
  obtain ⟨d,hd,hle⟩ := hc (productCondition p r) hr
  let a := (productConditionEquiv D R d).1
  let b := (productConditionEquiv D R d).2
  refine ⟨a,⟨b,?_⟩,?_⟩
  · simpa [productEmbedding,a,b] using hd
  · simpa [productEmbedding,a,b] using ((product_le_iff _ _).mp hle).1

/-- The first actual raw projection of a full indexed factorization is the
original designated column, including every prescribed zero. -/
theorem rawFirstReal_full_factor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hm : ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ A ↔ p ∈ F) :
    IndexedCohenAdaptiveReal.rawNatReal (leftFilter (leftFilter A)) =
      IndexedCohenAdaptiveReal.indexedColumnReal j₀ F := by
  have hc : leftFilter (leftFilter A) =
      natCohenPFilter (columnPFilter j₀ (originalConditionPFilter F)) := by
    ext p
    obtain ⟨q,rfl⟩ := natConditionOrderIso.surjective p
    exact (leftColumn_fullTwoColumnFactor j₀ j₁ hd F A hm q).trans
      (mem_natCohenPFilter _ q).symm
  rw [hc,IndexedCohenAdaptiveReal.rawNatReal_columnPFilter]

/-- The second raw projection is the second original designated column. -/
theorem rawSecondReal_full_factor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hm : ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ A ↔ p ∈ F) :
    IndexedCohenAdaptiveReal.rawNatReal (rightFilter (leftFilter A)) =
      IndexedCohenAdaptiveReal.indexedColumnReal j₁ F := by
  have hc : rightFilter (leftFilter A) =
      natCohenPFilter (columnPFilter j₁ (originalConditionPFilter F)) := by
    ext p
    obtain ⟨q,rfl⟩ := natConditionOrderIso.surjective p
    exact (rightColumn_fullTwoColumnFactor j₀ j₁ hd F A hm q).trans
      (mem_natCohenPFilter _ q).symm
  rw [hc,IndexedCohenAdaptiveReal.rawNatReal_columnPFilter]

/-- Raw two-column genericity is re-presented by an actual independent triple
filter and then by the actual reservoir pair filter. Both common traces are
retained, as are the full extension and the entire untouched filter. -/
theorem exists_raw_reservoir_context_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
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
      (∀ d, d ∈ T ↔ productEmbedding tripleCodedRawEmbedding d ∈ F) ∧
      (letI := sourcePreorder X
       ∀ d, productEmbedding (ReservoirCodedForcing.encodedEmbedding X) d ∈ G ↔
         productEmbedding (sourceEmbedding X) d ∈ T) := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  have hRaw : rawProductSet ∈ M := ZFSetClosure.prod_mem hM hZF hN hN
  have hORaw : forcingOrderTable (P := rawProductSet) ∈ M :=
    productForcingOrderTable_mem_zf hM hZF hN hN hON hON
  have hTriple := tripleSet_mem_zf hM hZF hw X hX
  have hId := WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hTriple
  obtain ⟨T,ht,he,hr,hm⟩ := exists_product_model_generic_same_codedExtension_zf
    tripleCodedRawEmbedding (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding
    hM hZF hw hTriple hRaw hTriple hR
    (ReservoirRawProjectionTable.triple_projectionTable_mem_zf hM hZF hw) hId
    hORaw (tripleOrderTable_mem_zf hM hZF hw X hX) hOR
    tripleCodedRawEmbedding_dense (fun p => ⟨p,le_rfl⟩) F hg
  obtain ⟨G,hgG,heG,hrG,hmG⟩ := exists_context_model_generic_same_codedExtension_zf
    hM hZF hw X hX hR hOR T ht
  refine ⟨T,G,ht,hgG,he,heG,hr,hrG.trans hr,?_,hmG⟩
  intro d
  simpa [productEmbedding] using hm d

/-- The ordinary reservoir pair has an actual raw two-column realization,
with full extension, right filter, and the entire dense trace preserved. -/
theorem exists_pair_raw_context_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M) (hR : R ∈ M)
    (hOR : forcingOrderTable (P := R) ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      rightFilter G = rightFilter F ∧
      (∀ d, productEmbedding pairCodedRawEmbedding d ∈ G ↔ d ∈ F) := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  have hRaw : rawProductSet ∈ M := ZFSetClosure.prod_mem hM hZF hN hN
  have hORaw : forcingOrderTable (P := rawProductSet) ∈ M :=
    productForcingOrderTable_mem_zf hM hZF hN hN hON hON
  have hPair := AdaptiveCohenGroundTables.pairSet_mem hM hZF hw X hX
  have hOPair := AdaptiveCohenGroundTables.pairOrderTable_mem hM hZF hw X hX
  obtain ⟨G,hgG,he,hr,hm⟩ := exists_product_model_generic_same_codedExtension_zf
    (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding pairCodedRawEmbedding
    hM hZF hw hPair hPair hRaw hR
    (WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hPair)
    (ReservoirRawProjectionTable.pair_projectionTable_mem_zf hM hZF hw)
    hOPair hORaw hOR (fun p => ⟨p,le_rfl⟩) pairCodedRawEmbedding_dense F hg
  refine ⟨G,hgG,he,hr,?_⟩
  intro d
  simpa [productEmbedding] using hm d

/-- Reverse the full two-column factorization in the original model. This
returns an ordinary indexed generic, not merely a generic on the right factor. -/
theorem exists_indexed_of_raw_context_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (G : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet
      (restrictedConditionSet (twoColumnComplement j₀ j₁))) E → ∃ p ∈ G, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ G} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H = rightFilter G ∧
      (∀ p, p ∈ H ↔ fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G) := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hRaw := ZFSetClosure.prod_mem hM hZF hN hN
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hFull := ZFSetClosure.prod_mem hM hZF hRaw hR
  have hOF := fullTwoColumnFactorOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  have hGraph : projectionTable (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding ∈ M := by
    rw [fullTwoColumnFactor_projectionTable]
    exact twoColumnFactorGraph_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  obtain ⟨H,_,_,hm,hgen⟩ := exists_model_generic_transport_zf hM hZF
    (fullTwoColumnFactorOrderIso j₀ j₁ hd).toOrderEmbedding
    (OrderIso.refl (CodedCondition (conditionSet I))).toOrderEmbedding
    (fun q => ⟨(fullTwoColumnFactorOrderIso j₀ j₁ hd).symm q,by simp⟩)
    (fun p => ⟨p,le_rfl⟩)
    hFull hP hP hOF hO hGraph
    (WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hP) G hg
  have hm' : ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ G ↔ p ∈ H :=
    fun p => (hm p).symm
  exact ⟨H,hgen,(fullTwoColumnFactor_codedExtension_eq_zf hM hZF hw hI hP hO
    j₀ j₁ hd h₀ h₁ H G hm').symm,
    (rightFilter_fullTwoColumnFactor j₀ j₁ hd H G hm').symm,hm⟩

/-- Construct the indexed reservoir in the original model, retaining the
intermediate filters and their common traces. The off-both filter is unchanged. -/
theorem exists_indexed_reservoir_context_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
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
      (∀ d, d ∈ T ↔ productEmbedding tripleCodedRawEmbedding d ∈ A) ∧
      (letI := sourcePreorder X
       ∀ d, productEmbedding (ReservoirCodedForcing.encodedEmbedding X) d ∈ G ↔
         productEmbedding (sourceEmbedding X) d ∈ T) ∧
      (∀ d, productEmbedding pairCodedRawEmbedding d ∈ B ↔ d ∈ G) ∧
      (∀ p, p ∈ H ↔ fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ B) := by
  dsimp only
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hOR := twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  obtain ⟨A,hmA,hgA,heA,hrA⟩ := exists_fullTwoColumnFactor_same_codedExtension_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ F hg
  obtain ⟨T,G,hgT,hgG,heT,heG,hrT,hrG,hmT,hmG⟩ :=
    exists_raw_reservoir_context_zf hM hZF hw X hX hR hOR A hgA
  obtain ⟨B,hgB,heB,hrB,hmB⟩ := exists_pair_raw_context_zf hM hZF hw X hX hR hOR G hgG
  obtain ⟨H,hgH,heH,hrH,hmH⟩ := exists_indexed_of_raw_context_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ B hgB
  exact ⟨A,T,G,B,H,hmA,hgA,hgT,hgG,hgB,hgH,
    heA.trans (heT.trans (heG.trans (heB.trans heH))),
    heA.trans (heT.trans heG),hrH.trans (hrB.trans (hrG.trans hrA)),
    hrA,hrT,hrG,hrB,hmT,hmG,hmB,hmH⟩

/-- The reservoir tables and M-genericity imply cofinality of the source filter. -/
theorem reservoir_context_sourceCofinal_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M) (hR : R ∈ M)
    (hOR : forcingOrderTable (P := R) ∈ M)
    (G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) :
    letI := sourcePreorder X
    SourceCofinal (productEmbedding (ReservoirCodedForcing.encodedEmbedding X)) G := by
  let := sourcePreorder X
  have hD := sourceSet_mem_zf hM hZF hw X hX
  have hP := AdaptiveCohenGroundTables.pairSet_mem hM hZF hw X hX
  exact sourceCofinal_of_model_generic_zf hM hZF
    (productEmbedding (ReservoirCodedForcing.encodedEmbedding X))
    (productEmbedding_dense _ (encodedEmbedding_dense X))
    (ZFSetClosure.prod_mem hM hZF hP hR) (ZFSetClosure.prod_mem hM hZF hD hR)
    (productForcingOrderTable_mem_zf hM hZF hP hR
      (AdaptiveCohenGroundTables.pairOrderTable_mem hM hZF hw X hX) hOR)
    (productEmbedding_projectionTable_mem_zf _ hM hZF hD hP hR
      (encodedProjectionTable_mem_zf hM hZF hw X hX)) G hg

/-- The first real of the constructed pair is the insertion of the original
source into the first raw column. -/
theorem firstReal_context_eq_insert_original_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M) (hR : R ∈ M)
    (hOR : forcingOrderTable (P := R) ∈ M)
    (A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)))
    (T : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)))
    (G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E)
    (hmT : ∀ d, d ∈ T ↔ productEmbedding tripleCodedRawEmbedding d ∈ A)
    (hmG : letI := sourcePreorder X
       ∀ d, productEmbedding (ReservoirCodedForcing.encodedEmbedding X) d ∈ G ↔
         productEmbedding (sourceEmbedding X) d ∈ T) :
    AdaptiveInsertionFilterReals.firstReal (leftFilter G) =
      CohenInsertion.insertSet X (IndexedCohenAdaptiveReal.rawNatReal (leftFilter (leftFilter A))) := by
  let := sourcePreorder X
  have ht : ∀ d,
      productEmbedding (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding d ∈ T ↔
      productEmbedding tripleCodedRawEmbedding d ∈ A := by
    intro d
    simpa [productEmbedding] using hmT d
  have hr := left_trace_of_product_trace tripleCodedRawEmbedding
    (OrderIso.refl (CodedCondition tripleSet)).toOrderEmbedding A T ht
  exact ReservoirActualReals.firstReal_eq_insertSet_original_left_zf hM hZF hw X hX
    (leftFilter A) (leftFilter T) (leftFilter G) (fun t => (hr t).symm)
    (left_sourceCofinal_of_product _ G
      (reservoir_context_sourceCofinal_zf hM hZF hw X hX hR hOR G hg))
    (left_trace_of_product_trace (sourceEmbedding X) (ReservoirCodedForcing.encodedEmbedding X) T G hmG)
    (leftFilter_model_generic_zf hM hZF hR G hg)

/-- Pair-word cofinality in an ordinary raw-product generic is constructed
from the original raw tables and the actual dense initial-word embedding. -/
theorem pair_raw_sourceCofinal_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
    (B : Order.PFilter (CodedCondition rawProductSet))
    (hg : ∀ E ∈ M, CodedDense rawProductSet E → ∃ p ∈ B, p.val ∈ E) :
    SourceCofinal pairCodedRawEmbedding B := by
  have hN := natCohenConditionSet_mem_zf hM hZF hw
  have hON := natCohenOrderTable_mem_zf hM hZF hw
  exact sourceCofinal_of_model_generic_zf hM hZF pairCodedRawEmbedding
    pairCodedRawEmbedding_dense (ZFSetClosure.prod_mem hM hZF hN hN)
    (AdaptiveCohenGroundTables.pairSet_mem hM hZF hw X hX)
    (productForcingOrderTable_mem_zf hM hZF hN hN hON hON)
    (ReservoirRawProjectionTable.pair_projectionTable_mem_zf hM hZF hw) B hg

/-- Literal initial-word bounds on the two original projections give exactly
the product bound used by the same-condition prefix transport. -/
theorem prefix_raw_le_factor {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (hd : ColumnsDisjoint j₀ j₁) (a b : List Bool)
    (q : CodedCondition (conditionSet I))
    (ha : initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q))
    (hb : initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q)) :
    pairCodedRawEmbedding (CohenPrefixConeTransport.prefixPoint a b) ≤
      (productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd q)).1 := by
  have hp : pairCodedRawEmbedding (CohenPrefixConeTransport.prefixPoint a b) =
      productCondition (natConditionOrderIso (initialWordGraph a))
        (natConditionOrderIso (initialWordGraph b)) := by
    have hn : CohenPrefixConeTransport.prefixPoint a b =
        pairConditionOrderIso (Coding.PrefixConeOrder.prefixCondition a b) := by
      apply CodedCondition.ext
      rfl
    rw [hn,pairCodedRawEmbedding_apply]
    change rawProductOrderIso
      (initialWordGraph (CohenInsertion.AdaptiveResidual.readWordPair
        (Coding.PrefixConeOrder.prefixCondition a b).val).1,
       initialWordGraph (CohenInsertion.AdaptiveResidual.readWordPair
        (Coding.PrefixConeOrder.prefixCondition a b).val).2) = _
    simp only [Coding.PrefixConeOrder.prefixCondition,
      CohenInsertion.AdaptiveResidual.readWordPair_wordPairCode]
    rfl
  rw [hp, ← productCondition_equiv
    ((productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd q)).1),
    productCondition_le_iff, fullTwoColumnFactor_columns]
  exact ⟨natConditionOrderIso.le_iff_le.mpr ha,natConditionOrderIso.le_iff_le.mpr hb⟩


end TuringJump.Models.IndexedCohenReservoirTransport
