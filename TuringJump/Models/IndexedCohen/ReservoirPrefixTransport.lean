module

public import TuringJump.Models.IndexedCohen.ReservoirTransport

/-! Actual indexed reservoir and fixed-prefix re-presentation endpoints. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.IndexedCohenReservoirTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen.Coding WordPairCohenGroundEmbedding ReservoirRawColumnEmbedding
open AdaptiveInsertionCodedForcing ReservoirCodedForcing AdaptiveInsertionFilterReals
open IndexedCohenAdaptiveReal CohenPrefixConeTransport
attribute [local instance] natCohenPreorder pairPreorder triplePreorder rawProductPreorder


/-- The complement anchor has exactly the original assignments outside S. -/
theorem mem_complement_anchor {I : ZFSet.{0}} (S : Set I)
    (q : CodedCondition (conditionSet I)) (i : I) (b : Bool) :
    ((orderEquiv I).symm (includeRestricted S (projectCondition S q))).Mem i b ↔
      i ∈ S ∧ ((orderEquiv I).symm q).Mem i b := by
  change ((orderEquiv I).symm (orderEquiv I
    (IndexedCohen.Condition.map (Function.Embedding.subtype (· ∈ S))
      (((orderEquiv I).symm q).restrict S)))).Mem i b ↔ _
  simp only [OrderIso.symm_apply_apply, IndexedCohen.Condition.mem_map]
  constructor
  · rintro ⟨j,rfl,hj⟩
    exact ⟨j.property, IndexedCohen.Condition.mem_restrict.mp hj⟩
  · rintro ⟨hi,hq⟩
    exact ⟨⟨i,hi⟩,rfl,IndexedCohen.Condition.mem_restrict.mpr hq⟩

/-- Restricting an extension of a supported anchor still extends that anchor. -/
theorem complement_anchor_le {I : ZFSet.{0}} (S : Set I)
    (q p : CodedCondition (conditionSet I)) (hqp : q ≤ p)
    (hp : ∀ i ∈ ((orderEquiv I).symm p).support, i ∈ S) :
    includeRestricted S (projectCondition S q) ≤ p := by
  apply (orderEquiv I).symm.le_iff_le.mp
  rw [IndexedCohen.Condition.le_iff]
  intro i b hb
  exact (mem_complement_anchor S q i b).mpr
    ⟨hp i (IndexedCohen.Condition.mem_support.mpr ⟨b,hb⟩),
      IndexedCohen.Condition.le_iff.mp ((orderEquiv I).symm.monotone hqp) i b hb⟩

/-- In particular neither replaced column occurs in the complement anchor. -/
theorem complement_anchor_fresh {I : ZFSet.{0}} (j₀ j₁ : ℕ ↪ I)
    (q : CodedCondition (conditionSet I)) :
    (∀ n, j₀ n ∉ ((orderEquiv I).symm
      (includeRestricted (twoColumnComplement j₀ j₁)
        (projectCondition (twoColumnComplement j₀ j₁) q))).support) ∧
    (∀ n, j₁ n ∉ ((orderEquiv I).symm
      (includeRestricted (twoColumnComplement j₀ j₁)
        (projectCondition (twoColumnComplement j₀ j₁) q))).support) := by
  constructor <;> intro n hn <;>
    obtain ⟨b,hb⟩ := IndexedCohen.Condition.mem_support.mp hn
  · have h := (mem_complement_anchor _ q _ b).mp hb
    exact h.1.1 ⟨n,rfl⟩
  · have h := (mem_complement_anchor _ q _ b).mp hb
    exact h.1.2 ⟨n,rfl⟩

private theorem exists_indexed_reservoir_prefix_complement_context_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    let R := restrictedConditionSet (twoColumnComplement j₀ j₁)
    ∃ A : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
    ∃ T : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)),
    ∃ G K : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
    ∃ B : Order.PFilter (CodedCondition (ZFSet.prod rawProductSet R)),
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ A ↔ p ∈ F) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ A, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod tripleSet R) E → ∃ p ∈ T, p.val ∈ E) ∧
      (∀ d, d ∈ T ↔ productEmbedding tripleCodedRawEmbedding d ∈ A) ∧
      (letI := sourcePreorder X
       ∀ d, productEmbedding (ReservoirCodedForcing.encodedEmbedding X) d ∈ G ↔
         productEmbedding (sourceEmbedding X) d ∈ T) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ K, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod rawProductSet R) E → ∃ p ∈ B, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H =
        restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      firstReal (leftFilter K) = Coding.BinaryGeneric.prependSet a (firstReal (leftFilter G)) ∧
      secondReal (leftFilter K) = Coding.BinaryGeneric.prependSet b (secondReal (leftFilter G)) ∧
      (∀ d, productEmbedding pairCodedRawEmbedding d ∈ B ↔ d ∈ K) ∧
      (∀ p, p ∈ H ↔ fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ B) ∧
      (∀ q, projectCondition (twoColumnComplement j₀ j₁) q ∈
        restrictedPFilter (twoColumnComplement j₀ j₁) F →
        initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q) →
        initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q) → q ∈ H) := by
  dsimp only
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hOR := twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  obtain ⟨A,T,G,B₀,H₀,hmA,hgA,hgT,hgG,hgB₀,hgH₀,heH₀,heG,hrH₀,hrA,hrT,hrG,hrB₀,hmT,hmG,hmB₀,hmH₀⟩ :=
    exists_indexed_reservoir_context_zf hM hZF hw X hX hI hP hO j₀ j₁ hd h₀ h₁ F hg
  obtain ⟨K,hgK,heK,hrK,hfirst,hsecond,hprefix⟩ :=
    exists_product_prefix_generic_same_extension_zf hM hZF hw hR hOR a b G hgG
  obtain ⟨B,hgB,heB,hrB,hmB⟩ := exists_pair_raw_context_zf hM hZF hw X hX hR hOR K hgK
  obtain ⟨H,hgH,heH,hrH,hmH⟩ := exists_indexed_of_raw_context_zf
    hM hZF hw hI hP hO j₀ j₁ hd h₀ h₁ B hgB
  have hrGF := hrG.trans hrA
  refine ⟨A,T,G,K,B,H,hmA,hgA,hgT,hmT,hmG,hgG,hgK,hgB,hgH,heG.trans (heK.trans (heB.trans heH)),heG,
    hrH.trans (hrB.trans (hrK.trans hrGF)),hfirst,hsecond,hmB,hmH,?_⟩
  intro q hq ha hb
  have hle := prefix_raw_le_factor j₀ j₁ hd a b q ha hb
  let r := (productConditionEquiv _ _ (fullTwoColumnFactorOrderIso j₀ j₁ hd q)).2
  have hr : r ∈ rightFilter G := by
    rw [hrGF]
    simpa only [r, fullTwoColumnFactor_right] using hq
  have hb := (hmB (productCondition (prefixPoint a b) r)).mpr (hprefix r hr)
  apply (hmH q).mpr
  apply Order.PFilter.mem_of_le (x := productEmbedding pairCodedRawEmbedding
    (productCondition (prefixPoint a b) r)) _ hb
  rw [productEmbedding_productCondition]
  change productCondition _ r ≤ fullTwoColumnFactorOrderIso j₀ j₁ hd q
  rw [← productCondition_equiv (fullTwoColumnFactorOrderIso j₀ j₁ hd q),productCondition_le_iff]
  exact ⟨hle,le_rfl⟩

/-- Complement-only preservation; q may touch both replaced columns. -/
theorem exists_indexed_reservoir_prefix_complement_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet
      (restrictedConditionSet (twoColumnComplement j₀ j₁)))),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet
        (restrictedConditionSet (twoColumnComplement j₀ j₁))) E → ∃ p ∈ G, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H =
        restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      indexedColumnReal j₀ H =
        Coding.BinaryGeneric.prependSet a (CohenInsertion.insertSet X (indexedColumnReal j₀ F)) ∧
      indexedColumnReal j₁ H = Coding.BinaryGeneric.prependSet b (secondReal (leftFilter G)) ∧
      firstReal (leftFilter G) = CohenInsertion.insertSet X (indexedColumnReal j₀ F) ∧
      (∀ q, projectCondition (twoColumnComplement j₀ j₁) q ∈
        restrictedPFilter (twoColumnComplement j₀ j₁) F →
        initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q) →
        initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q) → q ∈ H) := by
  have hR := twoColumnComplementConditionSet_mem_zf hM hZF hw hI hP j₀ j₁ h₀ h₁
  have hOR := twoColumnComplementOrderTable_mem_zf hM hZF hw hI hP hO j₀ j₁ h₀ h₁
  obtain ⟨A,T,G,K,B,H,hmA,hgA,hgT,hmT,hmG,hgG,hgK,hgB,hgH,heH,heG,hrH,hfirst,hsecond,hmB,hmH,hq⟩ :=
    exists_indexed_reservoir_prefix_complement_context_zf hM hZF hw X hX hI hP hO j₀ j₁ hd h₀ h₁ a b F hg
  have hInsert : firstReal (leftFilter G) = CohenInsertion.insertSet X (indexedColumnReal j₀ F) := by
    rw [firstReal_context_eq_insert_original_zf hM hZF hw X hX hR hOR A T G hgG hmT hmG,
      rawFirstReal_full_factor j₀ j₁ hd F A hmA]
  have hTrace := left_trace_of_product_trace
    (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding pairCodedRawEmbedding K B
    (by intro d; simpa [productEmbedding] using hmB d)
  have hCof := pair_raw_sourceCofinal_zf hM hZF hw X hX (leftFilter B)
    (leftFilter_model_generic_zf hM hZF hR B hgB)
  have hReals := ReservoirActualReals.raw_pair_reals_eq_of_cofinal_trace
    (leftFilter B) (leftFilter K) hCof hTrace
  have hSource : ∀ p, fullTwoColumnFactorOrderIso j₀ j₁ hd p ∈ B ↔ p ∈ H :=
    fun p => (hmH p).symm
  refine ⟨H,G,hgH,hgG,heH,hrH,?_,?_,hInsert,hq⟩
  · rw [← rawFirstReal_full_factor j₀ j₁ hd H B hSource,hReals.1,hfirst,hInsert]
  · rw [← rawSecondReal_full_factor j₀ j₁ hd H B hSource,hReals.2,hsecond]


/-- Restore the original program condition from its complement and fixed prefixes. -/
theorem exists_indexed_reservoir_prefix_through_complement_zf {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (X : Set ℕ) (hX : realSet X ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j₀ j₁ : ℕ ↪ I) (hd : ColumnsDisjoint j₀ j₁)
    (h₀ : columnIndexFunctionGraph j₀ ∈ M) (h₁ : columnIndexFunctionGraph j₁ ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I)) (hq : projectCondition (twoColumnComplement j₀ j₁) q ∈
      restrictedPFilter (twoColumnComplement j₀ j₁) F)
    (ha : initialWordGraph a ≤ columnProjection j₀ ((orderEquiv I).symm q))
    (hb : initialWordGraph b ≤ columnProjection j₁ ((orderEquiv I).symm q)) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      q ∈ H ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement j₀ j₁) H =
        restrictedPFilter (twoColumnComplement j₀ j₁) F ∧
      indexedColumnReal j₀ H =
        Coding.BinaryGeneric.prependSet a (CohenInsertion.insertSet X (indexedColumnReal j₀ F)) ∧
      Forcing.InitialSegment b (setReal (indexedColumnReal j₁ H)) ∧
      codedNameEval (CodedCondition.val '' (H : Set (CodedCondition (conditionSet I)))) (columnName j₀) =
        realSet (Coding.BinaryGeneric.prependSet a (CohenInsertion.insertSet X (indexedColumnReal j₀ F))) := by
  obtain ⟨H,G,hgH,hgG,he,hr,hfirst,hsecond,hinsert,hqH⟩ :=
    exists_indexed_reservoir_prefix_complement_zf hM hZF hw X hX hI hP hO j₀ j₁ hd h₀ h₁ a b F hg
  refine ⟨H,hgH,hqH q hq ha hb,he,hr,hfirst,?_,?_⟩
  · rw [hsecond]
    exact Coding.BinaryGeneric.initialSegment_prependSet b _
  · rw [eval_columnName_eq_realSet_indexedColumnReal,hfirst]

end TuringJump.Models.IndexedCohenReservoirTransport
