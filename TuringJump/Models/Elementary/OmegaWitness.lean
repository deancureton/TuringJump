module

public import TuringJump.Models.Elementary.Enumeration
public import TuringJump.Coding.Standard.OmegaTruth

/-! # Actual finite standard-omega witnesses for enumerated membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding.MembershipSyntax

theorem enumerated_standardOmegaWitness
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M) :
    letI := natMembershipStructure (natRelation e)
    StandardOmegaWitness (natRelation e) (omegaIndex e hw) (zeroIndex e hn) (numeralIndex e hn) := by
  let := natMembershipStructure (natRelation e)
  refine ⟨?_,?_,rfl,numeralIndex_injective e hn,
    realize_numeralIndex_successor e hn,natRelation_omegaIndex_iff e hn hw⟩
  · apply (enumerated_realize_formula e _ _).mpr
    rw [realize_standardOmegaFormula]
    simp only [Matrix.cons_val_fin_one,enumeration_omegaIndex]
  · apply (enumerated_realize_formula e _ _).mpr
    rw [realize_emptyObjectFormula]
    simpa only [Matrix.cons_val_zero,zeroIndex,enumeration_numeralIndex] using finiteOrdinal_zero_value

theorem enumerated_omegaGraphCondition
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M)
    (hn : ∀ n, finiteOrdinal n ∈ M) (hw : omega ∈ M) :
    OmegaGraphCondition (natRelation e) (Sat (natRelation e))
      (fun n u => numeralIndex e hn n = u) := by
  let := natMembershipStructure (natRelation e)
  exact (enumerated_standardOmegaWitness e hn hw).realizes_graph _ (fun _ => Iff.rfl)

end TuringJump.Models
