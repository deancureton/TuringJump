module

public import TuringJump.Coding.Abstract.OmegaUniqueness
public import TuringJump.Coding.Membership.OmegaGraphEnumeration

/-! # Uniqueness of standard omega enumerations in the original relation -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)

include hR hExt

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Literal empty and successor semantics determine the external enumeration,
independently of the names used for omega and zero. -/
theorem StandardOmegaWitness.enumeration_unique
    {ω₀ z₀ ω₁ z₁ : ℕ} {f₀ f₁ : ℕ → ℕ}
    (h₀ : StandardOmegaWitness R ω₀ z₀ f₀)
    (h₁ : StandardOmegaWitness R ω₁ z₁ f₁) : f₀ = f₁ := by
  funext n
  induction n with
  | zero =>
    rw [h₀.2.2.1, h₁.2.2.1]
    exact emptyFormula_unique R hR hExt h₀.2.1 h₁.2.1
  | succ n ih =>
    apply hExt
    intro u
    rw [(successorFormula_semantics R hR _ _).mp (h₀.2.2.2.2.1 n) u,
      (successorFormula_semantics R hR _ _).mp (h₁.2.2.2.2.1 n) u, ih]

set_option linter.concreteInstances false in
/-- The original recognizer graph agrees with any existing standard enumeration
of the same extensional membership relation; no graph correctness is assumed. -/
theorem OmegaGraphCondition.graph_iff_of_standardOmegaWitness
    {F : ℕ → ℕ → Prop} (hF : OmegaGraphCondition R (Sat R) F)
    {ω z : ℕ} {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f) :
    ∀ n u, F n u ↔ f n = u := by
  obtain ⟨ω', z', f', h', hgraph⟩ := hF.construct_with_graph R hR
  have he := StandardOmegaWitness.enumeration_unique R hR hExt h' h
  simpa only [he] using hgraph

end TuringJump.Coding.MembershipSyntax
