module

public import TuringJump.Coding.Membership.SchemaNumeric
public import TuringJump.Coding.Membership.SchemaTruth

/-! # One finite numeric sentence recognizing the full literal membership theory -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language OrderLanguage OrderLanguage.NumericFormula Models

noncomputable def basicTruthNumeric (i : BasicMembershipAxiom) : TruthFormula 0 :=
  satTerm (numeral (encode (ofSentence (basicMembershipAxiomSentence i)))) .zero

noncomputable def basicTheoryNumeric : TruthFormula 0 :=
  (basicTruthNumeric .extensionality).conj ((basicTruthNumeric .empty).conj (
  (basicTruthNumeric .pairing).conj ((basicTruthNumeric .union).conj (
  (basicTruthNumeric .powerset).conj ((basicTruthNumeric .infinity).conj (
  (basicTruthNumeric .foundation).conj (basicTruthNumeric .choice)))))))

theorem realize_basicTheoryNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      basicTheoryNumeric Fin.elim0 ↔
      ∀ i, S (encode (ofSentence (basicMembershipAxiomSentence i))) 0 := by
  simp only [basicTheoryNumeric,realize_conj,basicTruthNumeric,satTerm,
    NumericFormula.Realize,ComputationTerm.eval,eval_numeral,truthPredicates,
    show (1 : Fin 2) ≠ 0 by decide,ite_false]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ i
    cases i with
    | extensionality => exact h0
    | empty => exact h1
    | pairing => exact h2
    | union => exact h3
    | powerset => exact h4
    | infinity => exact h5
    | foundation => exact h6
    | choice => exact h7
  · intro h
    exact ⟨h .extensionality,h .empty,h .pairing,h .union,
      h .powerset,h .infinity,h .foundation,h .choice⟩

noncomputable def fullTheoryNumeric : TruthFormula 0 :=
  uniformTruthNumeric.conj (separationNumeric.conj (replacementNumeric.conj basicTheoryNumeric))

-- The structure parameter ranges over arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem model_membershipTheory_iff [membershipLanguage.Structure ℕ] :
    (ℕ ⊨ membershipTheory) ↔
      (ℕ ⊨ membershipSchemaTheory) ∧ ∀ i, ℕ ⊨ basicMembershipAxiomSentence i := by
  simp only [Theory.model_iff,membershipTheory,Set.mem_union]
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (Or.inl hφ),fun i => h _ (Or.inr ⟨i,rfl⟩)⟩
  · rintro ⟨hs,hb⟩ φ (hφ | ⟨i,rfl⟩)
    · exact hs φ hφ
    · exact hb i

set_option linter.concreteInstances false in
/-- The recognized theory includes all original first-order separation and replacement instances,
not an assumed decidable theory-code predicate. -/
theorem realize_fullTheoryNumeric [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (V : ℕ → Prop) (S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      fullTheoryNumeric Fin.elim0 ↔ V = Valid ∧ S = Sat R ∧ (ℕ ⊨ membershipTheory) := by
  rw [fullTheoryNumeric,realize_conj,realize_uniformTruthNumeric,
    realize_conj,realize_separationNumeric,realize_conj,realize_replacementNumeric,
    realize_basicTheoryNumeric]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,hs,hr,hb⟩
    refine ⟨rfl,rfl,model_membershipTheory_iff.mpr ⟨?_,?_⟩⟩
    · exact (model_schemaTheory_iff_uniform R hR).mpr ⟨hs,hr⟩
    · intro i
      exact (sat_ofSentence R hR _ 0).mp (hb i)
  · rintro ⟨rfl,rfl,h⟩
    obtain ⟨hs,hb⟩ := model_membershipTheory_iff.mp h
    obtain ⟨hsep,hrep⟩ := (model_schemaTheory_iff_uniform R hR).mp hs
    exact ⟨⟨rfl,rfl⟩,hsep,hrep,fun i => (sat_ofSentence R hR _ 0).mpr (hb i)⟩

end TuringJump.Coding.MembershipSyntax
