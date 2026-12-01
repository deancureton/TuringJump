module

public import TuringJump.Models.SetForcing.UnionClosure
public import TuringJump.Models.SetForcing.ValuationAxioms

/-! Literal union preservation for arbitrary set forcing. The imported generic
empty, extensionality, pairing, foundation and infinity results apply unchanged. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The actual union name belongs to the original ground model and
evaluates to the actual union, giving extension closure without extra fields. -/
theorem codedExtension_sUnion_mem {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M) {x : ZFSet}
    (hx : x ∈ codedExtension M {q | q ∈ genericFilterSet P F}) :
    ZFSet.sUnion x ∈ codedExtension M {q | q ∈ genericFilterSet P F} := by
  obtain ⟨σ,hσ,rfl⟩ := (mem_codedExtension _ _ _).mp hx
  exact (mem_codedExtension _ _ _).mpr
    ⟨codedUnionName σ,codedUnionName_mem hM ht hP hOrder hσ,
      codedNameEval_codedUnionName F σ⟩

theorem codedExtension_union_axiom {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      unionSentence :=
  membershipSetStructure_union (codedExtension_transitive M _ hM)
    (fun _ hx => codedExtension_sUnion_mem F hM ht hP hOrder hx)

/-- Six literal basic axioms, with all union-name obligations constructed.
Infinity uses the displayed inclusion of the original ground in its extension. -/
theorem codedExtension_basic_axioms {M : ZFSet}
    (F : Order.PFilter (CodedCondition P)) (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M)
    (top : CodedCondition P) (htopF : top ∈ F)
    (hMN : M ⊆ codedExtension M {q | q ∈ genericFilterSet P F}) :
    let N := codedExtension M {q | q ∈ genericFilterSet P F}
    (membershipSetStructure N ⊨ emptySentence) ∧
    (membershipSetStructure N ⊨ extensionalitySentence) ∧
    (membershipSetStructure N ⊨ pairingSentence) ∧
    (membershipSetStructure N ⊨ foundationSentence) ∧
    (membershipSetStructure N ⊨ unionSentence) ∧
    (membershipSetStructure N ⊨ infinitySentence) := by
  have htopM : top.val ∈ M := hM _ hP top.mem
  have htopG : top.val ∈ genericFilterSet P F :=
    (mem_genericFilterSet P F top.val).mpr ⟨top, htopF, rfl⟩
  obtain ⟨he, hx, hp, hf⟩ := TuringJump.Models.codedExtension_basic_axioms
    {q | q ∈ genericFilterSet P F} top.val hM ht htopM htopG
  exact ⟨he, hx, hp, hf, codedExtension_union_axiom F hM ht hP hOrder,
    TuringJump.Models.codedExtension_infinity _ hM ht hMN⟩

end SetForcing
end TuringJump.Models
