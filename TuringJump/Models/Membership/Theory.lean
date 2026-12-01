module

public import TuringJump.Models.Membership.BasicAxioms

/-! # Membership schema theory

The theory combines the eight basic axioms with all Separation and Replacement
instances. The ambient membership structure satisfies it, as do its elementary
submodels. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

inductive MembershipSchemaIndex
  | separation (n : ℕ) (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Unit))
  | replacement (n : ℕ) (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))

noncomputable def membershipSchemaSentence : MembershipSchemaIndex → membershipLanguage.Sentence
  | .separation n φ =>
    ((separationFormula φ (0 : Fin (n+1))).relabel
      (Sum.inr : Fin (n+1) → Empty ⊕ Fin (n+1))).iAlls (Fin (n+1))
  | .replacement n φ =>
    ((replacementFormula φ (0 : Fin (n+1))).relabel
      (Sum.inr : Fin (n+1) → Empty ⊕ Fin (n+1))).iAlls (Fin (n+1))

noncomputable def membershipSchemaTheory : membershipLanguage.Theory :=
  Set.range membershipSchemaSentence

theorem setUniverse_realize_schema (i : MembershipSchemaIndex) :
    SetUniverse ⊨ membershipSchemaSentence i := by
  cases i with
  | separation n φ =>
    simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,
      Formula.realize_relabel]
    intro v
    exact realize_separationFormula φ 0 v
  | replacement n φ =>
    simp only [membershipSchemaSentence,Sentence.Realize,Formula.realize_iAlls,
      Formula.realize_relabel]
    intro v
    exact realize_replacementFormula φ 0 v

theorem setUniverse_model_schemaTheory : SetUniverse ⊨ membershipSchemaTheory := by
  rw [Theory.model_iff]
  rintro φ ⟨i,rfl⟩
  exact setUniverse_realize_schema i


/-- Literal ZFC-style membership theory: eight basic axioms, including choice,
and all first-order separation and replacement instances. -/
noncomputable def membershipTheory : membershipLanguage.Theory :=
  membershipSchemaTheory ∪ Set.range basicMembershipAxiomSentence

theorem setUniverse_model_membershipTheory : SetUniverse ⊨ membershipTheory := by
  rw [Theory.model_iff]
  intro φ hφ
  rcases hφ with hφ | ⟨i,rfl⟩
  · have h := setUniverse_model_schemaTheory
    rw [Theory.model_iff] at h
    exact h φ hφ
  · exact realize_basicMembershipAxiomSentence i

theorem elementary_model_membershipTheory
    (S : membershipLanguage.ElementarySubstructure SetUniverse) :
    S ⊨ membershipTheory := by
  rw [Theory.model_iff]
  intro φ hφ
  have h := setUniverse_model_membershipTheory
  rw [Theory.model_iff] at h
  exact (S.subtype.map_sentence φ).mpr (h φ hφ)


end TuringJump.Models
