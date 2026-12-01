module

public import TuringJump.Degrees.Classical
public import TuringJump.Computability.Oracle.Computability
public import Mathlib.Data.Set.Countable

/-! Countable column joins of arbitrary classical sets. No effective enumeration
of the input sequence is assumed. The join is an upper bound, with no assertion
that it is a least upper bound or independent of the chosen enumeration. -/

@[expose] public section

namespace TuringJump

def column (G : Set ℕ) (i : ℕ) : Set ℕ := {n | Nat.pair i n ∈ G}

/-- Store the i-th set in the i-th column of the standard natural pairing. -/
def countableJoin (A : ℕ → Set ℕ) : Set ℕ :=
  {p | p.unpair.2 ∈ A p.unpair.1}

@[simp] theorem mem_countableJoin_pair (A : ℕ → Set ℕ) (i n : ℕ) :
    Nat.pair i n ∈ countableJoin A ↔ n ∈ A i := by
  simp [countableJoin]

/-- Each individual column is recovered by a fixed computable map. -/
theorem setReducible_countableJoin (A : ℕ → Set ℕ) (i : ℕ) :
    SetReducible (A i) (countableJoin A) :=
  SetReducible.of_computable_preimage
    (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).to_comp
    (fun n => (mem_countableJoin_pair A i n).symm)

namespace ClassicalDegree

/-- A sequence of degrees has an upper bound formed from chosen set representatives. -/
theorem exists_upperBound_sequence (d : ℕ → ClassicalDegree) :
    ∃ b : ClassicalDegree, ∀ i, d i ≤ b := by
  have hrep : ∀ i, ∃ A : Set ℕ, ofSet A = d i := by
    intro i
    exact Quotient.inductionOn (d i) (fun A => ⟨A, rfl⟩)
  choose A hA using hrep
  refine ⟨ofSet (countableJoin A), fun i => ?_⟩
  rw [← hA i]
  exact setReducible_countableJoin A i

/-- Every countable collection of classical degrees is bounded above.
The empty collection is explicitly bounded by the degree of the empty set. -/
theorem bddAbove_of_countable {S : Set ClassicalDegree} (hS : S.Countable) :
    BddAbove S := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨d, hd⟩ := hS.exists_eq_range hne
    obtain ⟨b, hb⟩ := exists_upperBound_sequence d
    refine ⟨b, fun a ha => ?_⟩
    rw [hd] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hb i
  · refine ⟨ofSet ∅, fun a ha => ?_⟩
    exact (hne ⟨a, ha⟩).elim

end ClassicalDegree
end TuringJump
