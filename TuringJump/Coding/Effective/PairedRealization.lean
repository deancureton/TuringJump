module

public import TuringJump.Coding.Effective.Positive
public import TuringJump.Coding.Effective.Negative

/-! Actual effective paired coding from a uniformly computable infinite
introreducible column array. Both clauses and bounds use the same constructed
union pair; no coding object or density hypothesis is assumed. -/

@[expose] public section
namespace TuringJump.Coding

/-- Effective paired coding, including both original positive and negative
clauses and the jump bound on the actual constructed parameters. -/
theorem exists_effective_paired_realization (B : Set ℕ) (A : ℕ → Set ℕ)
    (hA : ∀ k, (A k).Infinite)
    (hintro : ∀ k, ∀ J : Set ℕ, J ⊆ A k → J.Infinite → SetReducible (A k) J)
    (hjoint : ComputableIn {oracle B} (fun p : ℕ × ℕ => characteristic (A p.1) p.2)) :
    ∃ G₀ G₁ : Set ℕ,
      SetReducible G₀ (setJump B) ∧ SetReducible G₁ (setJump B) ∧
      (∀ k, ∃ C : Set ℕ, SetReducible C (setJoin G₀ (A k)) ∧
        SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k)) ∧
      ∀ Y : Set ℕ, SetReducible Y B → (∀ k, ¬ SetReducible (A k) Y) →
        ∀ Z, SetReducible Z (setJoin G₀ Y) →
          SetReducible Z (setJoin G₁ Y) → SetReducible Z Y := by
  exact ⟨effectiveUnionSet B A false,effectiveUnionSet B A true,
    effectiveUnionSet_reducible_jump B A hjoint false,
    effectiveUnionSet_reducible_jump B A hjoint true,
    effectiveUnion_positive B A hA hjoint,effectiveUnion_negative B A hintro⟩

end TuringJump.Coding
