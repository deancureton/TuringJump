module

public import TuringJump.Models.Reservoir.CodedForcing

/-! The mask and filler coordinates of an ordinary triple generic have unbounded
length. The actual numerical dense level sets are constructed in the same
original ZF ground, without assumed dense-family retention. -/

@[expose] public section
namespace TuringJump.Models.TripleWordGenericLevels
open FirstOrder SetForcing AdaptiveInsertionCodedForcing AdaptiveCohenGroundTables
open CohenInsertion.Reservoir
open ReservoirCodedForcing

attribute [local instance] triplePreorder

def LevelCode (N n : ℕ) : Prop :=
  CanonicalTripleCode n ∧ N < (readSourceTriple n).1.1.length ∧ N < (readSourceTriple n).1.2.length


theorem primrec_levelCode (N : ℕ) : PrimrecPred (LevelCode N) :=
  primrec_canonicalTripleCode.and
    ((Primrec.nat_lt.comp (Primrec.const N)
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp primrec_readSourceTriple)))).and
    (Primrec.nat_lt.comp (Primrec.const N)
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp primrec_readSourceTriple)))))

/-- The actual dense level set consists of standard numeral condition codes. -/
noncomputable def levelSet (N : ℕ) : ZFSet.{0} := realSet {n | LevelCode N n}


/-- Padding both actual words with false bits supplies a stronger condition
of arbitrary prescribed length, even above partial unequal word lengths. -/
theorem levelSet_dense (N : ℕ) : CodedDense tripleSet (levelSet N) := by
  let := @numeralConditionPreorder {n | CanonicalTripleCode n}
    (inferInstance : PartialOrder TripleCodeCondition).toPreorder
  intro p
  let n : TripleCodeCondition := (numeralConditionEquiv {n | CanonicalTripleCode n}).symm p
  let a := (readSourceTriple n.val).1.1 ++ List.replicate (N+1) false
  let b := (readSourceTriple n.val).1.2 ++ List.replicate (N+1) false
  let qn : TripleCodeCondition := ⟨sourceTripleCode ((a,b),(readSourceTriple n.val).2),
    congrArg sourceTripleCode (readSourceTriple_sourceTripleCode ((a,b),(readSourceTriple n.val).2))⟩
  let q : CodedCondition tripleSet := numeralConditionEquiv {n | CanonicalTripleCode n} qn
  have hNum : qn ≤ n := by
    change TripleCodeLe qn.val n.val
    simp only [TripleCodeLe,qn,readSourceTriple_sourceTripleCode]
    exact ⟨List.prefix_append _ _,List.prefix_append _ _,List.prefix_refl _⟩
  have hq : q ≤ p := by
    have h := (@numeralConditionOrderIso {n | CanonicalTripleCode n}
      (inferInstance : PartialOrder TripleCodeCondition).toPreorder).monotone hNum
    change q ≤ numeralConditionEquiv {n | CanonicalTripleCode n}
      ((numeralConditionEquiv {n | CanonicalTripleCode n}).symm p) at h
    rw [(numeralConditionEquiv {n | CanonicalTripleCode n}).apply_symm_apply p] at h
    exact h
  refine ⟨q,hq,?_⟩
  change (finiteOrdinal qn.val).value ∈ realSet {n | LevelCode N n}
  apply (finiteOrdinal_mem_realSet _ _).mpr
  refine ⟨qn.property,?_,?_⟩ <;>
    simp only [qn,readSourceTriple_sourceTripleCode,a,b,List.length_append,List.length_replicate] <;> omega

/-- Membership is precisely the two actual decoded word-length requirements. -/
theorem mem_levelSet_iff (N : ℕ) (p : CodedCondition tripleSet) :
    p.val ∈ levelSet N ↔
      N < (readSourceTriple ((numeralConditionEquiv {n | CanonicalTripleCode n}).symm p).val).1.1.length ∧
      N < (readSourceTriple ((numeralConditionEquiv {n | CanonicalTripleCode n}).symm p).val).1.2.length := by
  obtain ⟨n,rfl⟩ := (numeralConditionEquiv {n | CanonicalTripleCode n}).surjective p
  rw [Equiv.symm_apply_apply]
  change (finiteOrdinal n.val).value ∈ realSet {n | LevelCode N n} ↔ _
  rw [finiteOrdinal_mem_realSet]
  exact and_iff_right n.property


end TuringJump.Models.TripleWordGenericLevels
