module

public import TuringJump.Computability.Encoding
public import TuringJump.Coding.Membership.SchemaTruth
public import TuringJump.Models.Arithmetic.ArithmeticFormula

/-! # Fixed formula codes and external standard-omega witnesses -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

noncomputable def finiteFormulaCode {k : ℕ} (φ : membershipLanguage.Formula (Fin k)) : ℕ :=
  encode (ofBounded (Sum.elim Fin.val Fin.elim0) φ)

@[simp] theorem readCode_codeValuation {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    readCode (codeValuation a) i.val = a i := by
  simp [readCode,codeValuation,listOf,List.getD_eq_getElem?_getD]

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
theorem sat_finiteFormulaCode [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {k : ℕ} (φ : membershipLanguage.Formula (Fin k)) (a : Fin k → ℕ) :
    Sat R (finiteFormulaCode φ) (codeValuation a) ↔ φ.Realize a := by
  rw [finiteFormulaCode,sat_encode,evaluate_ofBounded R hR]
  have hv : (fun i : Fin k => readCode (codeValuation a) (Sum.elim Fin.val Fin.elim0 (Sum.inl i))) = a := by
    funext i
    exact readCode_codeValuation a i
  rw [hv]
  unfold Formula.Realize
  apply iff_of_eq
  congr 1
  exact Subsingleton.elim _ _

@[simp] theorem listOf_zero : listOf 0 = [] := by simp [listOf]

@[simp] theorem codeValuation_one (x : ℕ) : codeValuation ![x] = consCode x 0 := by
  simp [codeValuation,consCode,List.ofFn_succ]

@[simp] theorem codeValuation_two (x y : ℕ) :
    codeValuation ![x,y] = consCode x (consCode y 0) := by
  change Encodable.encode [x,y] = Encodable.encode (x :: listOf (consCode y 0))
  rw [listOf_consCode,listOf_zero]

noncomputable def omegaFormulaCode := finiteFormulaCode standardOmegaFormula
noncomputable def emptyFormulaCode := finiteFormulaCode (emptyObjectFormula (0 : Fin 1))
noncomputable def successorFormulaCode := finiteFormulaCode (setSuccessorFormula (0 : Fin 2) 1)

/-- A literal finite-condition interface for an external standard enumeration
of the model-defined omega. It is not an existence assumption in final constructions. -/
def OmegaGraphCondition (R S F : ℕ → ℕ → Prop) : Prop :=
  ∃ ω z, S omegaFormulaCode (consCode ω 0) ∧ S emptyFormulaCode (consCode z 0) ∧
    F 0 z ∧ (∀ n, ∃! u, F n u) ∧
    (∀ n m u, F n u → F m u → n = m) ∧
    (∀ n u v, F n u → F (n+1) v → S successorFormulaCode (consCode u (consCode v 0))) ∧
    ∀ u, R u ω ↔ ∃ n, F n u

set_option linter.concreteInstances false in
/-- Actual data for the standard natural domain of an arbitrary represented model. -/
def StandardOmegaWitness [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop) (ω z : ℕ) (f : ℕ → ℕ) : Prop :=
  standardOmegaFormula.Realize ![ω] ∧
    (emptyObjectFormula (0 : Fin 1)).Realize ![z] ∧ f 0 = z ∧
    Function.Injective f ∧
    (∀ n, (setSuccessorFormula (0 : Fin 2) 1).Realize ![f n,f (n+1)]) ∧
    ∀ u, R u ω ↔ ∃ n, f n = u

set_option linter.concreteInstances false in
theorem OmegaGraphCondition.construct [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {F : ℕ → ℕ → Prop} (h : OmegaGraphCondition R (Sat R) F) :
    ∃ ω z f, StandardOmegaWitness R ω z f := by
  classical
  obtain ⟨ω,z,hω,hz,h0,hfun,hinj,hs,hrange⟩ := h
  choose f hf huniq using hfun
  have hgraph (n u) : F n u ↔ f n = u :=
    ⟨fun hu => (huniq n u hu).symm,fun he => he ▸ hf n⟩
  refine ⟨ω,z,f,?_,?_,(hgraph 0 z).mp h0,?_,?_,?_⟩
  · exact (sat_finiteFormulaCode R hR standardOmegaFormula ![ω]).mp
      (by simpa [omegaFormulaCode] using hω)
  · exact (sat_finiteFormulaCode R hR (emptyObjectFormula (0 : Fin 1)) ![z]).mp
      (by simpa [emptyFormulaCode] using hz)
  · intro n m he
    exact hinj n m (f n) (hf n) (he ▸ hf m)
  · intro n
    exact (sat_finiteFormulaCode R hR (setSuccessorFormula (0 : Fin 2) 1) ![f n,f (n+1)]).mp
      (by simpa [successorFormulaCode] using hs n _ _ (hf n) (hf (n+1)))
  · intro u
    simpa only [hgraph] using hrange u

set_option linter.concreteInstances false in
theorem StandardOmegaWitness.realizes_graph [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {ω z : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f) :
    OmegaGraphCondition R (Sat R) (fun n u => f n = u) := by
  refine ⟨ω,z,?_,?_,h.2.2.1,?_,?_,?_,h.2.2.2.2.2⟩
  · simpa [omegaFormulaCode] using
      (sat_finiteFormulaCode R hR standardOmegaFormula ![ω]).mpr h.1
  · simpa [emptyFormulaCode] using
      (sat_finiteFormulaCode R hR (emptyObjectFormula (0 : Fin 1)) ![z]).mpr h.2.1
  · intro n
    exact ⟨f n,rfl,fun u hu => hu.symm⟩
  · intro n m u hn hm
    exact h.2.2.2.1 (hn.trans hm.symm)
  · intro n u v hn hv
    subst u
    subst v
    simpa [successorFormulaCode] using
      (sat_finiteFormulaCode R hR (setSuccessorFormula (0 : Fin 2) 1)
        ![f n,f (n+1)]).mpr (h.2.2.2.2.1 n)


end TuringJump.Coding.MembershipSyntax
