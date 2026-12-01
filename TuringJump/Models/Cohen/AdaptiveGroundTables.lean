module

public import TuringJump.Models.Insertion.AdaptiveInsertionCodedForcing

/-! Same-ground retention adapters for the actual numeral-coded adaptive
forcing. These lemmas identify the literal forcing tables, rather than only
isomorphic external relations. The final lemmas consume the concrete adaptive compiler and the literal
set-coded forcing, with no extra computability or table-membership premises. -/

@[expose] public section
namespace TuringJump.Models.AdaptiveCohenGroundTables
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder
open ZFNumericRelationCoding


/-- A proved primitive recursive predicate supplies its own characteristic
program; no computability field is introduced into the forcing data. -/
theorem reducible_of_primrecPred (A Y : Set ℕ)
    (hA : PrimrecPred (· ∈ A)) : SetReducible A Y := by
  classical
  have h := computableIn_comp_general (O := {oracle Y})
    (Primrec.dom_bool (fun b => if b then (1 : ℕ) else 0)).computableIn hA.decide.computableIn
  change ComputableIn {oracle Y} (characteristic A)
  apply h.of_eq
  intro n
  simp only [Part.some_inj]
  simp [characteristic]

open CohenInsertion.AdaptiveResidual

theorem canonicalCodes_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Y : Set ℕ) (hY : realSet Y ∈ M) : realSet {n | CanonicalWordPairCode n} ∈ M :=
  ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw Y hY _
    (reducible_of_primrecPred _ Y primrec_canonicalWordPairCode)


/-- Convert the actual paired numerical predicate to the literal relation
in the same original ground. -/
theorem relation_mem_of_reducible {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Y : Set ℕ) (hY : realSet Y ∈ M) (A : Set ℕ) (hA : SetReducible A Y) :
    naturalRelationGraph (fun n m => Nat.pair n m ∈ A) ∈ M := by
  apply naturalRelationGraph_mem_of_reducible_code hM hZF hw Y hY
  have he : pairedRelationCode (fun n m => Nat.pair n m ∈ A) = A := by
    ext n
    simp only [pairedRelationCode,Set.mem_ofPred_eq,Nat.pair_unpair]
  rw [he]
  exact hA

theorem ambientRelation_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Y : Set ℕ) (hY : realSet Y ∈ M) :
    naturalRelationGraph (fun n m => Nat.pair n m ∈ ambientOrderCode) ∈ M :=
  relation_mem_of_reducible hM hZF hw Y hY _
    (reducible_of_primrecPred _ Y primrec_ambientOrderCode)


open AdaptiveInsertionCodedForcing

/-- The actual ambient forcing is retained in the original ground. -/
theorem pairSet_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Y : Set ℕ) (hY : realSet Y ∈ M) : pairSet ∈ M :=
  canonicalCodes_mem hM hZF hw Y hY


/-- The literal adaptive forcing table belongs to the same original ground. -/
theorem pairOrderTable_mem {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (Y : Set ℕ) (hY : realSet Y ∈ M) :
    letI := sourcePreorder
    letI := pairPreorder
    forcingOrderTable (P := pairSet) ∈ M := by
  let := sourcePreorder
  let := pairPreorder
  rw [forcingOrderTable_pairPreorder]
  simpa only [ambientOrderCode, Set.mem_ofPred_eq, Nat.unpair_pair] using
    ambientRelation_mem hM hZF hw Y hY


end TuringJump.Models.AdaptiveCohenGroundTables
