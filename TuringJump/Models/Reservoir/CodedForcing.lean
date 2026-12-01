module

public import TuringJump.Cohen.Insertion.ReservoirNumerical
public import TuringJump.Models.Cohen.AdaptiveGroundTables
public import TuringJump.Models.DenseSuborders.NameClosure

/-! Literal set-coded common source and two ambient presentations for the
separate-reservoir construction. Every order is pinned to its numerical order. -/

@[expose] public section
namespace TuringJump.Models.ReservoirCodedForcing
open SetForcing SetForcing.DenseSuborder
open AdaptiveInsertionCodedForcing
open CohenInsertion CohenInsertion.Reservoir

noncomputable def tripleSet : ZFSet := realSet {n | CanonicalTripleCode n}
noncomputable def sourceSet (X : Set ℕ) : ZFSet := realSet (sourceDomain X)

@[instance_reducible] noncomputable def triplePreorder : Preorder (CodedCondition tripleSet) :=
  @numeralConditionPreorder {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder

@[instance_reducible] noncomputable def sourcePreorder (X : Set ℕ) :
    Preorder (CodedCondition (sourceSet X)) :=
  @numeralConditionPreorder (sourceDomain X)
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder

noncomputable def sourceEmbedding (X : Set ℕ) :
    letI := sourcePreorder X
    letI := triplePreorder
    CodedCondition (sourceSet X) ↪o CodedCondition tripleSet :=
  @numeralConditionEmbedding (sourceDomain X) {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder
    (CohenInsertion.Reservoir.sourceCodeEmbedding (setReal X))

theorem projectionTable_sourceEmbedding (X : Set ℕ) :
    letI := sourcePreorder X
    letI := triplePreorder
    projectionTable (sourceEmbedding X) = naturalRelationGraph
      (fun n m => ValidSourceCode (setReal X) n ∧ m = n) :=
  @projectionTable_numeralConditionEmbedding (sourceDomain X) {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder
    (CohenInsertion.Reservoir.sourceCodeEmbedding (setReal X)) id (fun _ => rfl)

theorem forcingOrderTable_triplePreorder :
    letI := triplePreorder
    forcingOrderTable (P := tripleSet) = naturalRelationGraph
      (fun n m => CanonicalTripleCode n ∧ CanonicalTripleCode m ∧ TripleCodeLe n m) :=
  @forcingOrderTable_numeralConditionPreorder {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder TripleCodeLe (fun _ _ => Iff.rfl)


noncomputable def encodedEmbedding (X : Set ℕ) :
    letI := sourcePreorder X
    letI := pairPreorder
    CodedCondition (sourceSet X) ↪o CodedCondition pairSet :=
  @numeralConditionEmbedding (sourceDomain X) {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    (CohenInsertion.Reservoir.encodedCodeEmbedding (setReal X))

theorem sourceEmbedding_dense (X : Set ℕ) :
    letI := sourcePreorder X
    letI := triplePreorder
    ∀ p : CodedCondition tripleSet, ∃ d : CodedCondition (sourceSet X), sourceEmbedding X d ≤ p :=
  @numeralConditionEmbedding_dense (sourceDomain X) {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder
    (CohenInsertion.Reservoir.sourceCodeEmbedding (setReal X))
    (CohenInsertion.Reservoir.sourceCodeEmbedding_dense (setReal X))

theorem encodedEmbedding_dense (X : Set ℕ) :
    letI := sourcePreorder X
    letI := pairPreorder
    ∀ p : CodedCondition pairSet, ∃ d : CodedCondition (sourceSet X), encodedEmbedding X d ≤ p :=
  @numeralConditionEmbedding_dense (sourceDomain X) {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    (CohenInsertion.Reservoir.encodedCodeEmbedding (setReal X))
    (CohenInsertion.Reservoir.encodedCodeEmbedding_dense (setReal X))

theorem projectionTable_encodedEmbedding (X : Set ℕ) :
    letI := sourcePreorder X
    letI := pairPreorder
    projectionTable (encodedEmbedding X) = naturalRelationGraph
      (fun n m => ValidSourceCode (setReal X) n ∧ m = forwardCode (setReal X) n) :=
  @projectionTable_numeralConditionEmbedding (sourceDomain X)
    {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    (inferInstance : PartialOrder (SourceCodeCondition (setReal X))).toPreorder
    (inferInstance : PartialOrder CohenInsertion.AdaptiveResidual.PairCodeCondition).toPreorder
    (CohenInsertion.Reservoir.encodedCodeEmbedding (setReal X)) (forwardCode (setReal X)) (fun _ => rfl)

open FirstOrder FirstOrder.Language

/-- The entire original source ambient forcing is retained, rather than just
its individual numeral conditions. -/
theorem tripleSet_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) : tripleSet ∈ M :=
  ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw X hX _
    (AdaptiveCohenGroundTables.reducible_of_primrecPred _ X primrec_canonicalTripleCode)

/-- The old-real-dependent balanced source domain is constructed in the same
original model from its proved actual computation. -/
theorem sourceSet_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) : sourceSet X ∈ M :=
  ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw X hX _
    (sourceDomain_reducible X)

theorem tripleOrderTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) :
    letI := triplePreorder
    forcingOrderTable (P := tripleSet) ∈ M := by
  let := triplePreorder
  rw [forcingOrderTable_triplePreorder]
  simpa only [tripleOrderCode, Set.mem_ofPred_eq, Nat.unpair_pair] using
    AdaptiveCohenGroundTables.relation_mem_of_reducible hM hZF hw X hX tripleOrderCode
      (AdaptiveCohenGroundTables.reducible_of_primrecPred _ X primrec_tripleOrderCode)

theorem sourceProjectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) :
    letI := sourcePreorder X
    letI := triplePreorder
    projectionTable (sourceEmbedding X) ∈ M := by
  let := sourcePreorder X
  let := triplePreorder
  rw [projectionTable_sourceEmbedding]
  simpa only [sourceIdentityGraph,Set.mem_ofPred_eq,Nat.unpair_pair] using
    AdaptiveCohenGroundTables.relation_mem_of_reducible hM hZF hw X hX _ (sourceIdentityGraph_reducible X)

theorem encodedProjectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) :
    letI := sourcePreorder X
    letI := pairPreorder
    projectionTable (encodedEmbedding X) ∈ M := by
  let := sourcePreorder X
  let := pairPreorder
  rw [projectionTable_encodedEmbedding]
  simpa only [forwardGraph,Set.mem_ofPred_eq,Nat.unpair_pair] using
    AdaptiveCohenGroundTables.relation_mem_of_reducible hM hZF hw X hX _ (forwardGraph_reducible X)


end TuringJump.Models.ReservoirCodedForcing
