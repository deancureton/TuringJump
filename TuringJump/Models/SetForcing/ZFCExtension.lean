module

public import TuringJump.Models.SetForcing.ChoiceGround
public import TuringJump.Models.SetForcing.ExtensionAxioms
public import TuringJump.Models.Cohen.ExtensionChoice
public import TuringJump.Models.Membership.ZFTheory
public import TuringJump.Models.Membership.ChoiceSemantics

/-! Full original membershipTheory in an arbitrary set-forcing extension,
from the actual native name closures and candidate coverage realized separately. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem codedExtension_model_membershipTheory_of_choice_ground
    (M : ZFSet) {A : ZFSet} (hprops : FixedLogicalGroundProperties (P := P) M A)
    (hsep : ∀ {n} (φ : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ σ ∈ M, separationName (P := P) {x | x ∈ M} φ v σ ∈ M)
    (hpow : ∀ C ∈ M, ∀ σ ∈ M, powersetName (P := P) {x | x ∈ M} C σ ∈ M)
    (hrange : ∀ {n} (φ : CodedCohen.Formula (n+2)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ σ ∈ M, ∀ C ∈ M,
        replacementRangeName (P := P) {x | x ∈ M} φ v σ C ∈ M)
    (hOrdinal : CodedCohen.OrdinalGroundCover M)
    (hGraph : ∀ top ∈ M, ∀ B ∈ M, valuationGraphName top B ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hLogical : LogicalTruth M F) (hCover : ReplacementCandidateCoverage M F) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      membershipTheory := by
  obtain ⟨hsubset,hBasic,hSep⟩ := codedExtension_separation_powerset M hprops hsep hpow F hLogical
  obtain ⟨_,ht,hTheory,_,_,_,_,hP,_⟩ := hprops
  let G := genericFilterSet P F
  let N := codedExtension M {q | q ∈ G}
  have hZF : membershipSetStructure N ⊨ membershipZFTheory := by
    rw [model_membershipZFTheory_iff]
    refine ⟨?_,hBasic⟩
    rw [Theory.model_iff]
    rintro φ ⟨i,rfl⟩
    cases i with
    | separation n φ => exact hSep n φ
    | replacement n φ =>
      exact codedExtension_realize_replacement_schema ht F hLogical hrange hCover n φ
  have hNTrans : N.IsTransitive := codedExtension_transitive M _ ht
  have hBasics : OrdinalCoverChoice.SeparationBasics N := ⟨hBasic,hSep⟩
  obtain ⟨top,htopF⟩ := F.nonempty
  have htopM : top.val ∈ M := ht P hP top.mem
  have htopG : top.val ∈ G := (mem_genericFilterSet P F _).mpr ⟨top,htopF,rfl⟩
  have hChoice : membershipSetStructure N ⊨ choiceSentence := by
    apply (realize_choiceSentence_iff_actual_choice hNTrans).mpr
    intro B hB hne
    exact CodedCohen.codedExtension_choice_property ht hTheory {q | q ∈ G} top.val
      htopG hsubset hBasics hOrdinal (fun B hB => hGraph top.val htopM B hB) B hB hne
  exact (model_membershipTheory_iff_zf_choice (membershipSetStructure N)).mpr ⟨hZF,hChoice⟩


end TuringJump.Models.SetForcing
