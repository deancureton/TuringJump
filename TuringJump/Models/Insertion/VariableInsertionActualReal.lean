module

public import TuringJump.Models.Insertion.VariableInsertionCodedForcing
public import TuringJump.Models.Insertion.VariableInsertionFilterReals
public import TuringJump.Models.Cohen.TripleGenericLevels

/-! Decoding source constraints and the first output word of independent-source
insertion at the natural-number-coded condition level. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.VariableInsertionActualReal
open FirstOrder SetForcing VariableInsertionCodedForcing
open AdaptiveInsertionCodedForcing (pairSet pairPreorder numeralConditionEquiv)
open CohenInsertion.VariableSource CohenInsertion.Reservoir
open VariableInsertionFilterReals

attribute [local instance] VariableInsertionCodedForcing.sourcePreorder
  ReservoirCodedForcing.triplePreorder pairPreorder

private theorem source_numeral (p : AlignedCodeCondition) :
    sourceEmbedding (numeralConditionEquiv {n | AlignedTripleCode n} p) =
      numeralConditionEquiv {n | CanonicalTripleCode n} (sourceCodeEmbedding p) := by
  change numeralConditionEquiv {n | CanonicalTripleCode n}
    (sourceCodeEmbedding ((numeralConditionEquiv {n | AlignedTripleCode n}).symm
      (numeralConditionEquiv {n | AlignedTripleCode n} p))) = _
  rw [Equiv.symm_apply_apply]

private theorem encoded_numeral (p : AlignedCodeCondition) :
    encodedEmbedding (numeralConditionEquiv {n | AlignedTripleCode n} p) =
      numeralConditionEquiv {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
        (encodedCodeEmbedding p) := by
  change numeralConditionEquiv {n | CohenInsertion.AdaptiveResidual.CanonicalWordPairCode n}
    (encodedCodeEmbedding ((numeralConditionEquiv {n | AlignedTripleCode n}).symm
      (numeralConditionEquiv {n | AlignedTripleCode n} p))) = _
  rw [Equiv.symm_apply_apply]

theorem sourceConstraint_aligned (d : CodedCondition sourceSet) :
    (sourceConstraint (sourceEmbedding d)).Aligned := by
  obtain ⟨p,rfl⟩ := (numeralConditionEquiv {n | AlignedTripleCode n}).surjective d
  rw [source_numeral]
  unfold sourceConstraint
  rw [ReservoirFilterReals.sourceWords_numeralConditionEquiv]
  change (decodedConstraint p.val).Aligned
  exact p.property.2

theorem encoded_first_word (d : CodedCondition sourceSet) :
    (AdaptiveInsertionFilterReals.conditionWords (encodedEmbedding d)).1 =
      (sourceConstraint (sourceEmbedding d)).output := by
  obtain ⟨p,rfl⟩ := (numeralConditionEquiv {n | AlignedTripleCode n}).surjective d
  rw [encoded_numeral,source_numeral,
    AdaptiveInsertionFilterReals.conditionWords_numeralConditionEquiv]
  unfold sourceConstraint
  rw [ReservoirFilterReals.sourceWords_numeralConditionEquiv]
  change (CohenInsertion.AdaptiveResidual.readWordPair (insertionCode p.val)).1 =
    (decodedConstraint p.val).output
  simp only [insertionCode,CohenInsertion.AdaptiveResidual.readWordPair_wordPairCode]


end TuringJump.Models.VariableInsertionActualReal
