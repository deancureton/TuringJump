module

public import TuringJump.Computability.Introreducible
public import Mathlib.Data.Set.Countable

/-! # Infinite introreducible representatives of countable degree families

A nonempty countable family admits a sequence of actual representatives, with
repetitions allowed. No antichain assumption is needed for this construction.
-/

@[expose] public section

namespace TuringJump.Coding

/-- Realize a bounded nonempty countable family by infinite introreducible sets.
The nonemptiness hypothesis permits enumeration even when the family is finite. -/
theorem exists_infinite_introreducible_representatives
    (B : Set ℕ) (S : Set ClassicalDegree) (hS : S.Countable) (hne : S.Nonempty)
    (hbound : ∀ a ∈ S, a ≤ ClassicalDegree.ofSet B) :
    ∃ A : ℕ → Set ℕ,
      Set.range (fun k => ClassicalDegree.ofSet (A k)) = S ∧
      (∀ k, (A k).Infinite) ∧
      (∀ k, SetReducible (A k) B) ∧
      (∀ k J, J ⊆ A k → J.Infinite → SetReducible (A k) J) := by
  classical
  obtain ⟨d, hd⟩ := hS.exists_eq_range hne
  have hreps : ∀ k, ∃ X : Set ℕ, ClassicalDegree.ofSet X = d k := by
    intro k
    exact Quotient.inductionOn (d k) (fun X => ⟨X, rfl⟩)
  choose X hX using hreps
  have hdegree (k : ℕ) :
      ClassicalDegree.ofSet (prefixRepresentative (X k)) = d k :=
    ((ClassicalDegree.ofSet_eq_iff _ _).mpr
      (prefixRepresentative_equivalent (X k))).trans (hX k)
  refine ⟨fun k => prefixRepresentative (X k), ?_, ?_, ?_, ?_⟩
  · simpa only [hdegree] using hd.symm
  · intro k
    exact infinite_prefixRepresentative (X k)
  · intro k
    apply (ClassicalDegree.ofSet_le_iff _ _).mp
    rw [hdegree]
    exact hbound (d k) (hd ▸ Set.mem_range_self k)
  · intro k J hJI hJ
    exact prefixRepresentative_introreducible hJI hJ

end TuringJump.Coding
