module

public import TuringJump.Models.ZF.ForcingSeparationPowerset
public import TuringJump.Models.ZF.ForcingReplacement

/-! Full original ZF in ordinary generic extensions of the same original ZF
model. Every name, dense-set, truth and schema obligation is constructed in the
imported proofs; no extension-theory or closure property is an input. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Every ordinary generic extension of the original transitive ZF ground
satisfies the entire original non-Choice theory. -/
theorem codedExtension_model_membershipZFTheory_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipZFTheory := by
  rw [model_membershipZFTheory_iff]
  refine ⟨?_,?_⟩
  · rw [Theory.model_iff]
    rintro phi ⟨schema,rfl⟩
    cases schema with
    | separation n phi => exact codedExtension_realize_separation_schema_zf hM hZF hω hP hO F hg n phi
    | replacement n phi => exact codedExtension_realize_replacement_schema_zf hM hZF hω hP hO F hg n phi
  · exact codedExtension_realize_basic_axiom_zf hM hZF hω hP hO F hg


end TuringJump.Models.SetForcing
