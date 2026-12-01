module

public import TuringJump.Coding.Standard.Arithmetic
public import TuringJump.Coding.Standard.PeanoRecognition

/-! # Realized codes satisfying standard-successor recognition

These are actual finite parameter tuples obtained from the original relation
coding theorem. No effective degree bound on the coding parameters is asserted.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open OrderLanguage

noncomputable def standardDomainCode : RelationCode 1 :=
  StandardArithmetic.parameters 1 Set.univ

theorem decoded_standardDomainCode (x : ClassicalDegree) :
    decodedUnary standardDomainCode x ↔ ∃ n, StandardArithmetic.degree n = x := by
  change (relationFormula 1).Realize
    (Sum.elim (fun _ => x) (StandardArithmetic.parameters 1 Set.univ)) ↔ _
  rw [StandardArithmetic.realize_parameters_global]
  constructor
  · rintro ⟨a,_,ha⟩
    exact ⟨a 0,(ha 0).symm⟩
  · rintro ⟨n,hn⟩
    exact ⟨(fun _ => n),Set.mem_univ _,fun _ => hn.symm⟩

noncomputable def standardDegreeEquiv : ℕ ≃ DecodedDomain standardDomainCode := by
  let f : ℕ → DecodedDomain standardDomainCode := fun n =>
    ⟨StandardArithmetic.degree n,(decoded_standardDomainCode _).mpr ⟨n,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro m n he
    exact StandardArithmetic.degree_injective (congrArg Subtype.val he)
  · intro x
    obtain ⟨n,hn⟩ := (decoded_standardDomainCode x.1).mp x.2
    exact ⟨n,Subtype.ext hn⟩

theorem decoded_standardSuccessor (m n : ℕ) :
    decodedBinary StandardArithmetic.successorParameters
      (StandardArithmetic.degree m) (StandardArithmetic.degree n) ↔ n = m+1 := by
  have he : (fun i : Fin 2 => if i=0 then StandardArithmetic.degree m
      else StandardArithmetic.degree n) =
      (fun i => StandardArithmetic.degree (![m,n] i)) := by
    funext i
    fin_cases i <;> rfl
  rw [decodedBinary,decodedRelation,he]
  exact StandardArithmetic.realize_successor m n

theorem actualStandardSuccessorAxioms :
    SuccessorAxioms standardDomainCode StandardArithmetic.successorParameters
      (StandardArithmetic.degree 0) :=
  successorAxioms_of_standard standardDomainCode StandardArithmetic.successorParameters
    standardDegreeEquiv decoded_standardSuccessor

theorem actualStandardCodeSubsetInduction :
    CodeSubsetInduction standardDomainCode StandardArithmetic.successorParameters
      (StandardArithmetic.degree 0) :=
  codeSubsetInduction_of_standard standardDomainCode StandardArithmetic.successorParameters
    standardDegreeEquiv (fun n => (decoded_standardSuccessor n (n+1)).mpr rfl)


end TuringJump.Coding
