module

public import TuringJump.Coding.Standard.OmegaNumeric
public import TuringJump.Coding.Arithmetic.FormulaContext
public import TuringJump.Coding.Abstract.OmegaUniqueness
public import TuringJump.Models.Elementary.OmegaWitness

/-! # Finite recognition of standard membership models with literal arithmetic

The arithmetic-existence sentence is part of the recognized type. Its actual
realization in every intended elementary model is proved below.
-/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models OrderLanguage OrderLanguage.NumericFormula

noncomputable def arithmeticExistenceFormula : membershipLanguage.Formula (Fin 0) :=
  (arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 4)) (Sum.inr 1)
    (Sum.inr 2) (Sum.inr 3)).iExs (Fin 4)

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem arithmeticExistenceFormula_iff [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1)) :
    arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → ℕ) ↔
      ∃ ω z a m : ℕ, (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m] := by
  rw [arithmeticExistenceFormula,Formula.realize_iExs]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b 0,b 1,b 2,b 3,?_⟩
    rw [← arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 Sum.inr (Sum.elim Fin.elim0 b)] at hb
    convert hb using 1
    funext i; fin_cases i <;> rfl
  · rintro ⟨ω,z,a,m,h⟩
    refine ⟨![ω,z,a,m],?_⟩
    exact (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 Sum.inr
      (Sum.elim Fin.elim0 ![ω,z,a,m])).mp h

noncomputable def arithmeticModelNumeric : OmegaNumericFormula 0 :=
  standardModelNumeric.conj (omegaSatTerm (finiteFormulaCode arithmeticExistenceFormula) .zero)

set_option linter.concreteInstances false in
theorem realize_arithmeticModelNumeric [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (V : ℕ → Prop) (S F : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (omegaPredicates R S F)
      arithmeticModelNumeric Fin.elim0 ↔
      V = Valid ∧ S = Sat R ∧ (ℕ ⊨ membershipTheory) ∧
      OmegaGraphCondition R S F ∧ arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → ℕ) := by
  rw [arithmeticModelNumeric,realize_conj,realize_standardModelNumeric R hR]
  have hc : codeValuation (Fin.elim0 : Fin 0 → ℕ) = 0 := by
    simp [codeValuation]
  simp only [omegaSatTerm,NumericFormula.Realize,ComputationTerm.eval,eval_numeral,omegaPredicates,Fin.isValue,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true]
  change (_ ∧ S (finiteFormulaCode arithmeticExistenceFormula) 0) ↔ _
  constructor
  · rintro ⟨⟨hV,hS,hT,hF⟩,hA⟩
    refine ⟨hV,hS,hT,hF,?_⟩
    rw [hS] at hA
    exact (sat_finiteFormulaCode R hR _ _).mp (by simpa only [hc] using hA)
  · rintro ⟨hV,hS,hT,hF,hA⟩
    refine ⟨⟨hV,hS,hT,hF⟩,?_⟩
    rw [hS]
    simpa only [hc] using (sat_finiteFormulaCode R hR _ _).mpr hA

set_option linter.concreteInstances false in
/-- A recognized model supplies actual arithmetic witnesses on the same standard natural
enumeration; no arithmetic correctness property is added. -/
theorem arithmeticModelNumeric_witnesses [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (V : ℕ → Prop) (S F : ℕ → ℕ → Prop)
    (h : NumericFormula.Realize truthOperations (fun _ => V) (omegaPredicates R S F)
      arithmeticModelNumeric Fin.elim0) :
    ∃ ω z a m f, StandardOmegaWitness R ω z f ∧
      (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m] := by
  obtain ⟨_,hS,hT,hF,hA⟩ := (realize_arithmeticModelNumeric R hR V S F).mp h
  rw [hS] at hF
  obtain ⟨ω,z,f,hw⟩ := hF.construct R hR
  obtain ⟨ω',z',a,m,ha⟩ := (arithmeticExistenceFormula_iff R hR).mp hA
  have ht := hT
  rw [Theory.model_iff] at ht
  have he := AbstractMembershipPairs.extensionality_of_sentence hR
    (ht _ (Or.inr ⟨.extensionality,rfl⟩))
  obtain ⟨hω',hz'⟩ := arithmeticGraphAxioms_names R hR (0 : Fin 4) 1 2 3 ![ω',z',a,m] ha
  exact ⟨ω',z',a,m,f,hw.rebase R hR he hω' hz',ha⟩

/-- The stronger recognized type is actually realized in every intended
standard elementary model, rather than introduced as an existence assumption. -/
theorem elementary_arithmeticExistenceFormula
    (M : membershipLanguage.ElementarySubstructure SetUniverse) :
    arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → M) := by
  apply (M.subtype.map_formula arithmeticExistenceFormula Fin.elim0).mp
  have hv : (M.subtype : M → SetUniverse) ∘ (Fin.elim0 : Fin 0 → M) = Fin.elim0 := by
    funext i; exact Fin.elim0 i
  rw [hv,arithmeticExistenceFormula,Formula.realize_iExs]
  refine ⟨![omega,finiteOrdinal 0,⟨naturalBinaryGraph (· + ·)⟩,
      ⟨naturalBinaryGraph (· * ·)⟩],?_⟩
  apply (realize_arithmeticGraphAxiomsFormula _ _ _ _ _).mpr
  exact (realize_arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3 _).mp
    canonical_arithmeticGraphAxiomsFormula

theorem enumerated_arithmeticExistenceFormula
    {M : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ M) :
    letI := natMembershipStructure (natRelation e)
    arithmeticExistenceFormula.Realize (Fin.elim0 : Fin 0 → ℕ) := by
  let := natMembershipStructure (natRelation e)
  apply (StrongHomClass.realize_formula (membershipEquiv e) arithmeticExistenceFormula).mp
  convert elementary_arithmeticExistenceFormula M using 1

end TuringJump.Coding.MembershipSyntax
