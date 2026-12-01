module

public import TuringJump.Models.Insertion.VariableInsertionRawEmbedding
public import TuringJump.Models.Reservoir.RawProjectionTable

/-! The literal independent-source projection table is retained in the original
transitive ZF ground containing omega. No oracle, countability, closure hypothesis,
or stream realization is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.VariableInsertionRawProjectionTable
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding CohenInsertion CohenInsertion.AdaptiveResidual
open CohenInsertion.Reservoir ReservoirRawColumnEmbedding WordPairCohenGroundEmbedding
open ZFNumericRelationCoding AdaptiveCohenGroundTables ZFPrimitiveOracleGraphs
open VariableInsertionRawEmbedding ReservoirRawProjectionTable

/-- Both edge values in both raw columns have primitive recursive tests. -/
private theorem primrec_sourceGraphs_edges (i : Fin 2) (b : Bool) :
    PrimrecRel (fun k n => (![(sourceGraphs k).1,(sourceGraphs k).2] i).Mem n b) := by
  fin_cases i
  · exact primrec_word_edges _
      (Primrec.snd.comp (Primrec.fst.comp primrec_readSourceTriple)) b
  · let c : ℕ → ℕ := fun k => wordPairCode
      ((readSourceTriple k).1.1,(readSourceTriple k).2)
    have hc : Primrec c := primrec_wordPairCode.comp
      ((Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)).pair
        (Primrec.snd.comp primrec_readSourceTriple))
    have h := (WordPairCohenProjectionTable.primrec_edge b).comp
      (hc.comp Primrec.fst) Primrec.snd
    apply h.of_eq
    intro p
    change WordPairCohenProjectionTable.edge b (c p.1) p.2 ↔
      (wordPairGraph (readSourceTriple p.1).1.1 (readSourceTriple p.1).2).Mem p.2 b
    simpa only [c,readWordPair_wordPairCode] using
      WordPairCohenProjectionTable.edge_iff b (c p.1) p.2


private theorem edgeTable_mem_of_primrec {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (R : ℕ → ℕ → Prop) (hR : PrimrecRel R) : naturalRelationGraph R ∈ M := by
  apply naturalRelationGraph_mem_of_reducible_code hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw)
  apply reducible_of_primrecPred
  exact hR.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)

/-- Guarded canonical triples, not the total decoder's junk inputs. -/
theorem sourceTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    twoGraphTable {n | CanonicalTripleCode n} sourceGraphs ∈ M := by
  have hA : realSet {n | CanonicalTripleCode n} ∈ M :=
    ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw ∅ (emptyReal_mem_of_omega_mem hM hw) _
      (reducible_of_primrecPred _ ∅ primrec_canonicalTripleCode)
  apply twoGraphTable_mem_zf hM hZF hw _ hA
  intro i b
  exact edgeTable_mem_of_primrec hM hZF hw _ (primrec_sourceGraphs_edges i b)

/-- Equality with the actual graph of the constructed dense embedding. -/
theorem projectionTable_sourceCodedRawEmbedding :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    projectionTable sourceCodedRawEmbedding =
      twoGraphTable {n | CanonicalTripleCode n} sourceGraphs := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  let : Preorder (CodedCondition (realSet {n | CanonicalTripleCode n})) :=
    ReservoirCodedForcing.triplePreorder
  apply projectionTable_eq_twoGraphTable
  intro n
  change (sourceCodedRawEmbedding (tripleConditionOrderIso n)).val = _
  rw [sourceCodedRawEmbedding_apply,rawProductOrderIso_val]
  rfl

/-- Same-original-ground retention of the literal graph-valued source map. -/
theorem source_projectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M) :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    projectionTable sourceCodedRawEmbedding ∈ M := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  rw [projectionTable_sourceCodedRawEmbedding]
  exact sourceTable_mem_zf hM hZF hw

end TuringJump.Models.VariableInsertionRawProjectionTable
