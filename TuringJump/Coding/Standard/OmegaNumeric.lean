module

public import TuringJump.Coding.Standard.OmegaTruth
public import TuringJump.Coding.Membership.TheoryNumeric

/-! # A finite numeric sentence recognizing an external standard omega graph -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language
open OrderLanguage OrderLanguage.NumericFormula

abbrev OmegaNumericFormula := NumericFormula (Fin 4) Unit (Fin 3)

def omegaPredicates (R S F : ℕ → ℕ → Prop) (i : Fin 3) : ℕ → ℕ → Prop :=
  if i = 0 then R else if i = 1 then S else F

def omegaSatTerm {n : ℕ} (code : ℕ) (l : TruthTerm n) : OmegaNumericFormula n :=
  .binary 1 (numeral code) l

def omegaGraphTerm {n : ℕ} (t u : TruthTerm n) : OmegaNumericFormula n := .binary 2 t u
def omegaRelationTerm {n : ℕ} (t u : TruthTerm n) : OmegaNumericFormula n := .binary 0 t u

noncomputable def omegaNumeric : OmegaNumericFormula 0 :=
  NumericFormula.ex (NumericFormula.ex (
    (omegaSatTerm omegaFormulaCode (consTerm (.var (0 : Fin 2)) .zero)).conj (
    (omegaSatTerm emptyFormulaCode (consTerm (.var (1 : Fin 2)) .zero)).conj (
    (omegaGraphTerm .zero (.var (1 : Fin 2))).conj (
    (NumericFormula.all (NumericFormula.ex (
      (omegaGraphTerm (.var (2 : Fin 4)) (.var 3)).conj
        (NumericFormula.all ((omegaGraphTerm (.var (2 : Fin 5)) (.var 4)).imp
          (NumericFormula.equal (.var 4) (.var 3))))))).conj (
    (NumericFormula.all (NumericFormula.all (NumericFormula.all (
      (omegaGraphTerm (.var (2 : Fin 5)) (.var 4)).imp
        ((omegaGraphTerm (.var 3) (.var 4)).imp
          (NumericFormula.equal (.var 2) (.var 3))))))).conj (
    (NumericFormula.all (NumericFormula.all (NumericFormula.all (
      (omegaGraphTerm (.var (2 : Fin 5)) (.var 3)).imp
        ((omegaGraphTerm (.unary 0 (.var 2)) (.var 4)).imp
          (omegaSatTerm successorFormulaCode
            (consTerm (.var 3) (consTerm (.var 4) .zero)))))))).conj
    (NumericFormula.all ((omegaRelationTerm (.var (2 : Fin 3)) (.var 0)).bicond
      (NumericFormula.ex (omegaGraphTerm (.var (3 : Fin 4)) (.var 2)))))
    )))))))

theorem realize_omegaNumeric (V : ℕ → Prop) (R S F : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (omegaPredicates R S F)
      omegaNumeric Fin.elim0 ↔ OmegaGraphCondition R S F := by
  simp only [omegaNumeric,realize_conj,realize_ex,realize_bicond,
    omegaSatTerm,omegaGraphTerm,omegaRelationTerm,consTerm,NumericFormula.Realize,
    ComputationTerm.eval,eval_numeral,truthOperations,omegaPredicates,Nat.unpair_pair,
    Fin.isValue,ite_true,show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 4) ≠ 0 by decide,show (2 : Fin 4) ≠ 1 by decide,ite_false,
    OmegaGraphCondition,ExistsUnique]
  simp [Fin.snoc,Fin.castPred,Fin.castLT]

/-- Full literal theory recognition and external standard omega share the same represented
membership relation and the same actual satisfaction relation. -/
noncomputable def standardModelNumeric : OmegaNumericFormula 0 :=
  (NumericFormula.mapBinary Fin.castSucc fullTheoryNumeric).conj omegaNumeric

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem realize_standardModelNumeric [Models.membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, FirstOrder.Language.Structure.RelMap
      (L := Models.membershipLanguage) FirstOrder.Language.orderRel.le a ↔ R (a 0) (a 1))
    (V : ℕ → Prop) (S F : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (omegaPredicates R S F)
      standardModelNumeric Fin.elim0 ↔
      V = Valid ∧ S = Sat R ∧ (ℕ ⊨ Models.membershipTheory) ∧ OmegaGraphCondition R S F := by
  have hb : omegaPredicates R S F ∘ (Fin.castSucc : Fin 2 → Fin 3) = truthPredicates R S := by
    funext i
    fin_cases i <;> rfl
  rw [standardModelNumeric,realize_conj,NumericFormula.realize_mapBinary,hb,
    realize_fullTheoryNumeric R hR,realize_omegaNumeric]
  tauto

end TuringJump.Coding.MembershipSyntax
