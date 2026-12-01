module

public import TuringJump.Models.Reservoir.CodedForcing
public import TuringJump.Cohen.Insertion.VariableNumerical

/-! Same-ground coding for the independent-source insertion construction.
Unlike adaptive insertion over an old real, the independent source will be
an actual generic coordinate. No source-real membership premise is imposed. -/

@[expose] public section
namespace TuringJump.Models.VariableInsertionCodedForcing
open FirstOrder SetForcing AdaptiveInsertionCodedForcing AdaptiveCohenGroundTables


/-- Primitive predicates are retained without choosing or assuming an old
oracle real. The empty characteristic oracle is constructed in the ground. -/
theorem primrec_realSet_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (A : Set ℕ) (hA : PrimrecPred (· ∈ A)) : realSet A ∈ M :=
  ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) A
    (reducible_of_primrecPred A ∅ hA)

/-- Literal numerical relation graphs use the same original model, not an
externally isomorphic copy of the required table. -/
theorem primrec_relation_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (A : Set ℕ) (hA : PrimrecPred (· ∈ A)) :
    naturalRelationGraph (fun n m => Nat.pair n m ∈ A) ∈ M :=
  relation_mem_of_reducible hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) A
    (reducible_of_primrecPred A ∅ hA)

open CohenInsertion.VariableSource

/-- Common source domain of actual aligned finite constraints. -/
noncomputable def sourceSet : ZFSet := realSet {n | AlignedTripleCode n}

theorem sourceSet_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    sourceSet ∈ M :=
  primrec_realSet_mem_zf hM hZF hw _ primrec_alignedTripleCode

/-- Exact source identity graph code, guarded by the actual common domain. -/
def sourceGraphCode : Set ℕ :=
  {n | AlignedTripleCode n.unpair.1 ∧ n.unpair.2 = n.unpair.1}

/-- Exact variable-source insertion graph code, including its full guard. -/
def encodedGraphCode : Set ℕ :=
  {n | AlignedTripleCode n.unpair.1 ∧ n.unpair.2 = insertionCode n.unpair.1}

private theorem primrec_sourceGraphCode : PrimrecPred (· ∈ sourceGraphCode) :=
  (primrec_alignedTripleCode.comp (Primrec.fst.comp Primrec.unpair)).and
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair))

private theorem primrec_encodedGraphCode : PrimrecPred (· ∈ encodedGraphCode) :=
  (primrec_alignedTripleCode.comp (Primrec.fst.comp Primrec.unpair)).and
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
      (primrec_insertionCode.comp (Primrec.fst.comp Primrec.unpair)))

theorem sourceGraph_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    naturalRelationGraph (fun n m => AlignedTripleCode n ∧ m = n) ∈ M := by
  simpa only [sourceGraphCode, Set.mem_ofPred_eq, Nat.unpair_pair] using
    primrec_relation_mem_zf hM hZF hw sourceGraphCode primrec_sourceGraphCode

theorem encodedGraph_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    naturalRelationGraph (fun n m => AlignedTripleCode n ∧ m = insertionCode n) ∈ M := by
  simpa only [encodedGraphCode, Set.mem_ofPred_eq, Nat.unpair_pair] using
    primrec_relation_mem_zf hM hZF hw encodedGraphCode primrec_encodedGraphCode

open SetForcing.DenseSuborder CohenInsertion.Reservoir

@[instance_reducible] noncomputable def sourcePreorder : Preorder (CodedCondition sourceSet) :=
  @numeralConditionPreorder {n | AlignedTripleCode n} alignedCodePartialOrder.toPreorder

noncomputable def sourceEmbedding :
    letI := sourcePreorder
    letI := ReservoirCodedForcing.triplePreorder
    CodedCondition sourceSet ↪o CodedCondition ReservoirCodedForcing.tripleSet :=
  @numeralConditionEmbedding {n | AlignedTripleCode n} {n | CanonicalTripleCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder sourceCodeEmbedding

noncomputable def encodedEmbedding :
    letI := sourcePreorder
    letI := pairPreorder
    CodedCondition sourceSet ↪o CodedCondition pairSet :=
  @numeralConditionEmbedding {n | AlignedTripleCode n}
    {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    encodedCodeEmbedding

theorem sourceEmbedding_dense :
    letI := sourcePreorder
    letI := ReservoirCodedForcing.triplePreorder
    ∀ p, ∃ d, sourceEmbedding d ≤ p :=
  @numeralConditionEmbedding_dense {n | AlignedTripleCode n} {n | CanonicalTripleCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder sourceCodeEmbedding
    sourceCodeEmbedding_dense

theorem encodedEmbedding_dense :
    letI := sourcePreorder
    letI := pairPreorder
    ∀ p, ∃ d, encodedEmbedding d ≤ p :=
  @numeralConditionEmbedding_dense {n | AlignedTripleCode n}
    {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    encodedCodeEmbedding encodedCodeEmbedding_dense

theorem projectionTable_sourceEmbedding :
    letI := sourcePreorder
    letI := ReservoirCodedForcing.triplePreorder
    projectionTable sourceEmbedding = naturalRelationGraph
      (fun n m => AlignedTripleCode n ∧ m = n) :=
  @projectionTable_numeralConditionEmbedding {n | AlignedTripleCode n} {n | CanonicalTripleCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder sourceCodeEmbedding id (fun _ => rfl)

theorem projectionTable_encodedEmbedding :
    letI := sourcePreorder
    letI := pairPreorder
    projectionTable encodedEmbedding = naturalRelationGraph
      (fun n m => AlignedTripleCode n ∧ m = insertionCode n) :=
  @projectionTable_numeralConditionEmbedding {n | AlignedTripleCode n}
    {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    alignedCodePartialOrder.toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    encodedCodeEmbedding insertionCode (fun _ => rfl)


end TuringJump.Models.VariableInsertionCodedForcing
