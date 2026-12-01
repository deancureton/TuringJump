module

public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Set.Basic

/-! # Full subset induction recognizes the standard successor structure

This is a mathematical categoricity lemma for concrete zero/successor data.
When used with degree relation codes, full induction must be obtained by actual
coding of every subset of the countable domain, not assumed model standardness.
-/

@[expose] public section

namespace TuringJump.Coding

def successorIterate {M : Type*} (zero : M) (next : M → M) : ℕ → M :=
  Nat.rec zero (fun _ x => next x)


theorem successorIterate_injective {M : Type*} (zero : M) (next : M → M)
    (hnext : Function.Injective next) (hzero : ∀ x, next x ≠ zero) :
    Function.Injective (successorIterate zero next) := by
  intro n m h
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact False.elim (hzero _ h.symm)
  | succ n ih =>
    cases m with
    | zero => exact False.elim (hzero _ h)
    | succ m =>
      apply congrArg Nat.succ
      exact ih (hnext h)

/-- Full induction over actual subsets, as distinct from first-order induction
restricted to internally definable subsets. -/
def FullSubsetInduction {M : Type*} (zero : M) (next : M → M) : Prop :=
  ∀ S : Set M, zero ∈ S → (∀ x ∈ S, next x ∈ S) → ∀ x, x ∈ S

theorem successorIterate_surjective {M : Type*} (zero : M) (next : M → M)
    (hind : FullSubsetInduction zero next) :
    Function.Surjective (successorIterate zero next) := by
  apply hind (Set.range (successorIterate zero next))
  · exact ⟨0,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨n+1,rfl⟩

/-- Construct the standard-number isomorphism from the concrete Peano data and
full subset induction. This does not assert that arbitrary coded models meet
these hypotheses. -/
noncomputable def standardSuccessorEquiv {M : Type*} (zero : M) (next : M → M)
    (hnext : Function.Injective next) (hzero : ∀ x, next x ≠ zero)
    (hind : FullSubsetInduction zero next) : ℕ ≃ M :=
  Equiv.ofBijective (successorIterate zero next)
    ⟨successorIterate_injective zero next hnext hzero,
      successorIterate_surjective zero next hind⟩


end TuringJump.Coding
