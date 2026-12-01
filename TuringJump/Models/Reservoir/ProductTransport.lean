module

public import TuringJump.Models.Reservoir.CodedForcing
public import TuringJump.Models.DenseSuborders.ProductTransport

/-! The actual original-model reservoir instance with the entire untouched
forcing context carried through the same generic extension. -/

@[expose] public section
namespace TuringJump.Models.ReservoirCodedForcing
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open AdaptiveInsertionCodedForcing

/-- Every model-specific table of the reservoir codec is constructed from the
old real. The original context R is carried unchanged, including its whole
filter, while the full generated extension is preserved. -/
theorem exists_context_model_generic_same_codedExtension_zf
    {M R : ZFSet} [Preorder (CodedCondition R)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) (hR : R ∈ M)
    (hOR : forcingOrderTable (P := R) ∈ M) :
    letI := triplePreorder
    letI := pairPreorder
    letI := sourcePreorder X
    ∀ F : Order.PFilter (CodedCondition (ZFSet.prod tripleSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod tripleSet R) E → ∃ p ∈ F, p.val ∈ E) →
      ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
        (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
        codedExtension M {p | p ∈ genericFilterSet (ZFSet.prod tripleSet R) F} =
          codedExtension M {p | p ∈ genericFilterSet (ZFSet.prod pairSet R) G} ∧
        rightFilter G = rightFilter F ∧
        (∀ d, productEmbedding (encodedEmbedding X) d ∈ G ↔
          productEmbedding (sourceEmbedding X) d ∈ F) := by
  let := triplePreorder
  let := pairPreorder
  let := sourcePreorder X
  intro F hg
  exact DenseSuborder.exists_product_model_generic_same_codedExtension_zf
    (sourceEmbedding X) (encodedEmbedding X) hM hZF hw
    (sourceSet_mem_zf hM hZF hw X hX) (tripleSet_mem_zf hM hZF hw X hX)
    (AdaptiveCohenGroundTables.pairSet_mem hM hZF hw X hX) hR
    (sourceProjectionTable_mem_zf hM hZF hw X hX) (encodedProjectionTable_mem_zf hM hZF hw X hX)
    (tripleOrderTable_mem_zf hM hZF hw X hX) (AdaptiveCohenGroundTables.pairOrderTable_mem hM hZF hw X hX)
    hOR (sourceEmbedding_dense X) (encodedEmbedding_dense X) F hg

end TuringJump.Models.ReservoirCodedForcing
