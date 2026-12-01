module

public import TuringJump.Models.Insertion.VariableInsertionCodedForcing
public import TuringJump.Models.DenseSuborders.ProductTransport

/-! Independent-source insertion carries the entire untouched forcing
context through the same original model and same whole extension. -/

@[expose] public section
namespace TuringJump.Models.VariableInsertionCodedForcing
open FirstOrder SetForcing SetForcing.DenseSuborder AdaptiveInsertionCodedForcing

/-- The context is retained verbatim. All insertion-specific domains and
literal tables are constructed from original ZF and omega alone. -/
theorem exists_context_model_generic_same_codedExtension_zf
    {M R : ZFSet} [Preorder (CodedCondition R)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M) :
    letI := sourcePreorder
    letI := ReservoirCodedForcing.triplePreorder
    letI := pairPreorder
    ∀ F : Order.PFilter (CodedCondition (ZFSet.prod ReservoirCodedForcing.tripleSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod ReservoirCodedForcing.tripleSet R) E →
        ∃ p ∈ F, p.val ∈ E) →
      ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
        (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ G, p.val ∈ E) ∧
        codedExtension M {p | p ∈ genericFilterSet (ZFSet.prod ReservoirCodedForcing.tripleSet R) F} =
          codedExtension M {p | p ∈ genericFilterSet (ZFSet.prod pairSet R) G} ∧
        rightFilter G = rightFilter F ∧
        (∀ d, productEmbedding encodedEmbedding d ∈ G ↔
          productEmbedding sourceEmbedding d ∈ F) := by
  let := sourcePreorder
  let := ReservoirCodedForcing.triplePreorder
  let := pairPreorder
  intro F hg
  have hempty : realSet (∅ : Set ℕ) ∈ M := by
    have he : realSet (∅ : Set ℕ) = (∅ : ZFSet) := by ext z; simp [realSet]
    rw [he]
    simpa only [finiteOrdinal_zero_value] using hM _ hw (finiteOrdinal_mem_omega 0)
  have hi : projectionTable sourceEmbedding ∈ M := by
    rw [projectionTable_sourceEmbedding]
    exact sourceGraph_mem_zf hM hZF hw
  have hj : projectionTable encodedEmbedding ∈ M := by
    rw [projectionTable_encodedEmbedding]
    exact encodedGraph_mem_zf hM hZF hw
  exact DenseSuborder.exists_product_model_generic_same_codedExtension_zf
    sourceEmbedding encodedEmbedding hM hZF hw (sourceSet_mem_zf hM hZF hw)
    (ReservoirCodedForcing.tripleSet_mem_zf hM hZF hw ∅ hempty)
    (AdaptiveCohenGroundTables.pairSet_mem hM hZF hw ∅ hempty) hR hi hj
    (ReservoirCodedForcing.tripleOrderTable_mem_zf hM hZF hw ∅ hempty)
    (AdaptiveCohenGroundTables.pairOrderTable_mem hM hZF hw ∅ hempty) hOR
    sourceEmbedding_dense encodedEmbedding_dense F hg

end TuringJump.Models.VariableInsertionCodedForcing
