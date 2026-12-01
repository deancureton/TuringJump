module

public import TuringJump.Models.Insertion.AdaptiveInsertionFilterReals

/-! Both finite word coordinates of an ordinary generic filter have unbounded
length. The actual numerical dense level sets are constructed in the same
original ZF ground, without assumed dense-family retention. -/

@[expose] public section
namespace TuringJump.Models.PairWordGenericLevels
open FirstOrder SetForcing AdaptiveInsertionCodedForcing AdaptiveCohenGroundTables
open CohenInsertion.AdaptiveResidual AdaptiveInsertionFilterReals

attribute [local instance] pairPreorder

def LevelCode (N n : ℕ) : Prop :=
  CanonicalWordPairCode n ∧ N < (readWordPair n).1.length ∧ N < (readWordPair n).2.length


theorem primrec_levelCode (N : ℕ) : PrimrecPred (LevelCode N) :=
  primrec_canonicalWordPairCode.and
    ((Primrec.nat_lt.comp (Primrec.const N)
      (Primrec.list_length.comp (Primrec.fst.comp primrec_readWordPair))).and
    (Primrec.nat_lt.comp (Primrec.const N)
      (Primrec.list_length.comp (Primrec.snd.comp primrec_readWordPair))))

/-- The actual dense level set consists of standard numeral condition codes. -/
noncomputable def levelSet (N : ℕ) : ZFSet.{0} := realSet {n | LevelCode N n}

theorem levelSet_mem_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M) (N : ℕ) : levelSet N ∈ M :=
  ZFOracleComputabilityClosure.reducible_realSet_mem hM hZF hw X hX _
    (reducible_of_primrecPred _ X (primrec_levelCode N))

/-- Padding both actual words with false bits supplies a stronger condition
of arbitrary prescribed length, even above partial unequal word lengths. -/
theorem levelSet_dense (N : ℕ) : CodedDense pairSet (levelSet N) := by
  let := @numeralConditionPreorder {n | CanonicalWordPairCode n}
    (inferInstance : PartialOrder PairCodeCondition).toPreorder
  intro p
  let n : PairCodeCondition := (numeralConditionEquiv {n | CanonicalWordPairCode n}).symm p
  let a := (readWordPair n.val).1 ++ List.replicate (N+1) false
  let b := (readWordPair n.val).2 ++ List.replicate (N+1) false
  let qn : PairCodeCondition := ⟨wordPairCode (a,b),
    congrArg wordPairCode (readWordPair_wordPairCode (a,b))⟩
  let q : CodedCondition pairSet := numeralConditionEquiv {n | CanonicalWordPairCode n} qn
  have hNum : qn ≤ n := by
    change CodeLe qn.val n.val
    simp only [CodeLe,qn,readWordPair_wordPairCode]
    exact ⟨List.prefix_append _ _,List.prefix_append _ _⟩
  have hq : q ≤ p := by
    have h := (@numeralConditionOrderIso {n | CanonicalWordPairCode n}
      (inferInstance : PartialOrder PairCodeCondition).toPreorder).monotone hNum
    change q ≤ numeralConditionEquiv {n | CanonicalWordPairCode n}
      ((numeralConditionEquiv {n | CanonicalWordPairCode n}).symm p) at h
    rw [(numeralConditionEquiv {n | CanonicalWordPairCode n}).apply_symm_apply p] at h
    exact h
  refine ⟨q,hq,?_⟩
  change (finiteOrdinal qn.val).value ∈ realSet {n | LevelCode N n}
  apply (finiteOrdinal_mem_realSet _ _).mpr
  refine ⟨qn.property,?_,?_⟩ <;>
    simp only [qn,readWordPair_wordPairCode,a,b,List.length_append,List.length_replicate] <;> omega

/-- Membership is precisely the two actual decoded word-length requirements. -/
theorem mem_levelSet_iff (N : ℕ) (p : CodedCondition pairSet) :
    p.val ∈ levelSet N ↔
      N < (readWordPair ((numeralConditionEquiv {n | CanonicalWordPairCode n}).symm p).val).1.length ∧
      N < (readWordPair ((numeralConditionEquiv {n | CanonicalWordPairCode n}).symm p).val).2.length := by
  obtain ⟨n,rfl⟩ := (numeralConditionEquiv {n | CanonicalWordPairCode n}).surjective p
  rw [Equiv.symm_apply_apply]
  change (finiteOrdinal n.val).value ∈ realSet {n | LevelCode N n} ↔ _
  rw [finiteOrdinal_mem_realSet]
  exact and_iff_right n.property

/-- Both coordinates have arbitrarily long conditions in every ordinary
generic over the original ZF model. The decoded words agree definitionally with
`AdaptiveInsertionFilterReals.conditionWords`; no prefix-union
real construction or assumed dense-level retention occurs here. -/
theorem wordLengths_unbounded_of_model_generic {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M)
    (F : Order.PFilter (CodedCondition pairSet))
    (hg : ∀ E ∈ M, CodedDense pairSet E → ∃ p ∈ F, p.val ∈ E) :
    ∀ N : ℕ, ∃ p ∈ F,
      N < (conditionWords p).1.length ∧ N < (conditionWords p).2.length := by
  intro N
  obtain ⟨p,hp,hLevel⟩ := hg (levelSet N) (levelSet_mem_zf hM hZF hw X hX N) (levelSet_dense N)
  exact ⟨p,hp,(mem_levelSet_iff N p).mp hLevel⟩

end TuringJump.Models.PairWordGenericLevels
