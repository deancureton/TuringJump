module

public import TuringJump.Coding.Standard.OmegaTruth

/-! # Standard omega extraction retaining the original recognizer graph -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Construct the actual standard omega enumeration from the literal finite
recognizer, preserving the exact original graph for native trace comparison. -/
theorem OmegaGraphCondition.construct_with_graph [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {F : ℕ → ℕ → Prop} (h : OmegaGraphCondition R (Sat R) F) :
    ∃ ω z f, StandardOmegaWitness R ω z f ∧ (∀ n u, F n u ↔ f n = u) := by
  classical
  obtain ⟨ω,z,hω,hz,h0,hfun,hinj,hs,hrange⟩ := h
  choose f hf huniq using hfun
  have hgraph (n u) : F n u ↔ f n = u :=
    ⟨fun hu => (huniq n u hu).symm,fun he => he ▸ hf n⟩
  refine ⟨ω,z,f,?_,hgraph⟩
  refine ⟨?_,?_,(hgraph 0 z).mp h0,?_,?_,?_⟩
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

end TuringJump.Coding.MembershipSyntax
