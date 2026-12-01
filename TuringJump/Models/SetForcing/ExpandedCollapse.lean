module

public import TuringJump.Models.SetForcing.AtomicHullClauses
public import TuringJump.Models.SetForcing.AtomicCollapse

/-! Actual atomic forcing preservation for any old set-coded preorder. Every
original condition is retained by fixing the original transitive old set. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem expansion_atomicForcing_collapse
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ atomicClausePredicates (P := P) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ atomicClausePredicates (P := P) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T) (p : CodedCondition P),
      (ForcesMem p σ.val.value τ.val.value ↔
        ForcesMem p (collapseElement e σ) (collapseElement e τ)) ∧
      (ForcesEq p σ.val.value τ.val.value ↔
        ForcesEq p (collapseElement e σ) (collapseElement e τ)) := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO
  have hPS : SetUniverse.mk P ∈ expandedMembershipReduct T := hS P hP
  have hcond : ∀ p : CodedCondition P, SetUniverse.mk p.val ∈ expandedMembershipReduct T :=
    fun p => (fixedConditionHull hA hS hP p).property
  apply atomicForcing_collapse_of_hull_clauses e hA hS hP
  · intro σ τ p
    exact expansion_hull_forcesMem_iff R f h0 T hPS hO hcond p σ τ
  · intro σ τ p
    exact expansion_hull_forcesEq_iff R f h1 T hPS hO hcond p σ τ

end TuringJump.Models.SetForcing
