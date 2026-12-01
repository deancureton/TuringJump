module

public import TuringJump.Coding.Index.Join

/-! # A countable presentation of the actual initial segment below an oracle

Valid indices form a subtype of the natural numbers, with no decision procedure
for validity assumed. The presentation covers every classical set degree below
`Y`; its equivalence relation is precisely equality of those ambient degrees.
-/

@[expose] public section

namespace TuringJump.Coding

/-- Actual total binary indices relative to `Y`. -/
abbrev GuardedIndex (Y : Set ℕ) := {e : ℕ // TotalBinary Y e}


/-- The degree represented by a guarded index, in the original classical initial segment. -/
def indexDegree (Y : Set ℕ) (e : GuardedIndex Y) :
    {d : ClassicalDegree // d ≤ ClassicalDegree.ofSet Y} :=
  ⟨ClassicalDegree.ofSet (indexedSet Y e.val), indexedSet_reducible Y e.val e.property⟩

/-- Every degree in the initial segment has a genuine guarded program index. -/
theorem indexDegree_surjective (Y : Set ℕ) : Function.Surjective (indexDegree Y) := by
  rintro ⟨d, hd⟩
  have h : ∀ d : ClassicalDegree, d ≤ ClassicalDegree.ofSet Y →
      ∃ e : GuardedIndex Y, ClassicalDegree.ofSet (indexedSet Y e.val) = d := by
    intro d
    refine Quotient.inductionOn d ?_
    intro X hX
    obtain ⟨e, he, hset⟩ := exists_totalBinary_index hX
    exact ⟨⟨e, he⟩, congrArg ClassicalDegree.ofSet hset⟩
  obtain ⟨e, he⟩ := h d hd
  exact ⟨e, Subtype.ext he⟩



end TuringJump.Coding
