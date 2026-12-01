module

public import TuringJump.Models.SetForcing.Ground
public import TuringJump.Models.SetForcing.AxiomNameFunctions
public import TuringJump.Models.SetForcing.BasicAxioms
public import TuringJump.Models.SetForcing.ExtensionSeparation
public import TuringJump.Models.SetForcing.ExtensionPowerset

/-! Separation and powerset closure of a set-forcing extension under the
retention and candidate-coverage hypotheses supplied by its axiom ground. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem codedExtension_separation_powerset (M : ZFSet) {A : ZFSet}
    (hprops : FixedLogicalGroundProperties (P := P) M A)
    (hsep : ∀ {n} (φ : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ M) → ∀ σ ∈ M, separationName (P := P) {x | x ∈ M} φ v σ ∈ M)
    (hpow : ∀ C ∈ M, ∀ σ ∈ M, powersetName (P := P) {x | x ∈ M} C σ ∈ M)
    (F : Order.PFilter (CodedCondition P)) (hLogical : LogicalTruth M F) :
    let N := codedExtension M {q | q ∈ genericFilterSet P F}
    M ⊆ N ∧
    (∀ a : BasicMembershipAxiom, a ≠ .choice →
      membershipSetStructure N ⊨ basicMembershipAxiomSentence a) ∧
    ∀ n (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit)),
      membershipSetStructure N ⊨ membershipSchemaSentence (.separation n φ) := by
  obtain ⟨_,ht,hTheory,_,_,_,_,hP,hO,hname,_⟩ := hprops
  obtain ⟨top,htopF⟩ := F.nonempty
  have htopM : top.val ∈ M := ht P hP top.mem
  let G := genericFilterSet P F
  have htopG : top.val ∈ G := (mem_genericFilterSet P F _).mpr ⟨top,htopF,rfl⟩
  let N := codedExtension M {q | q ∈ G}
  have hMN : M ⊆ N := subset_codedExtension M {q | q ∈ G} top.val htopG
    (fun x hx => (hname top.val htopM x hx).1)
  obtain ⟨he,hext,hpair,hfound,hunion,hinf⟩ :=
    codedExtension_basic_axioms F ht hTheory hP hO top htopF hMN
  refine ⟨hMN,?_,?_⟩
  · intro a ha
    cases a with
    | empty => exact he
    | extensionality => exact hext
    | pairing => exact hpair
    | union => exact hunion
    | infinity => exact hinf
    | foundation => exact hfound
    | powerset => exact codedExtension_realize_powerset ht hTheory hP F hLogical hsep hpow
    | choice => exact (ha rfl).elim
  · intro n φ
    exact codedExtension_realize_separation_schema ht F hLogical hsep n φ

end TuringJump.Models.SetForcing
