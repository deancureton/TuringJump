module

public import TuringJump.Models.SetForcing.PowersetName

/-! The literal powerset axiom for the actual extension, from concrete name
closure and actual bounded candidate coverage. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)

variable {P : ZFSet} [Preorder (CodedCondition P)]
open FirstOrder FirstOrder.Language

theorem codedExtension_realize_powerset
    {M : ZFSet} (ht : M.IsTransitive)
    (hTheory : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M)
    (F : Order.PFilter (CodedCondition P)) (hTruth : LogicalTruth M F)
    (hsep : ∀ {n} (φ : Formula (n+1)) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ∀ σ ∈ M, separationName (P := P) {x | x ∈ M} φ v σ ∈ M)
    (hpow : ∀ C ∈ M, ∀ σ ∈ M, powersetName (P := P) {x | x ∈ M} C σ ∈ M) :
    membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
      powersetSentence := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  have hN : N.IsTransitive := codedExtension_transitive M G ht
  have hnice : ∀ σ ∈ M, ∀ τ ∈ M, niceSubsetName (P := P) {x | x ∈ M} σ τ ∈ M := by
    intro σ hσ τ hτ
    exact hsep (.mem 1 0) ![τ] (by intro i; fin_cases i; exact hτ) σ hσ
  simp only [powersetSentence,Sentence.Realize,FirstOrder.Language.Formula.Realize,
    BoundedFormula.realize_all,BoundedFormula.realize_ex,
    BoundedFormula.realize_iff,BoundedFormula.realize_imp]
  intro a
  obtain ⟨σ,hσ,hval⟩ := (mem_codedExtension M G a.val.value).mp a.property
  obtain ⟨C,hC,_,hcover⟩ := exists_niceSubsetName_candidates ht hTheory hP F hTruth hσ hnice
  let W := powersetName (P := P) {x | x ∈ M} C σ
  have hW : W ∈ M := hpow C hC σ hσ
  have heval := codedNameEval_powersetName ht F hTruth hC hσ hcover
  let z : membershipSetStructure N :=
    ⟨⟨codedNameEval G W⟩,(mem_codedExtension M G _).mpr ⟨W,hW,rfl⟩⟩
  refine ⟨z,?_⟩
  intro y
  change y.val.value ∈ codedNameEval G W ↔
    ∀ x : membershipSetStructure N, x.val.value ∈ y.val.value → x.val.value ∈ a.val.value
  rw [heval,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,hsub⟩ x hx
    exact hval ▸ hsub hx
  · intro h
    refine ⟨y.property,?_⟩
    intro x hx
    have hxN : x ∈ N := hN.mem_trans hx y.property
    have hxa := h ⟨⟨x⟩,hxN⟩ hx
    exact hval.symm ▸ hxa

end TuringJump.Models.SetForcing
