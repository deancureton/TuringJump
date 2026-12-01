module

public import TuringJump.Degrees.Join

public import TuringJump.Inversion.Degree

/-! Join consequences of actual double-jump inversion on classical set degrees. -/

@[expose] public section

namespace TuringJump.ClassicalDegree

/-- An explicit double-jump bound on a join can be turned into a join equal to
the double jump of an actual degree extending `g`. -/
theorem exists_sup_eq_doubleJump_of_doubleJump_le_sup {a g : ClassicalDegree}
    (h : jump (jump g) ≤ a ⊔ g) :
    ∃ d : ClassicalDegree, g ≤ d ∧ a ⊔ d = jump (jump d) := by
  obtain ⟨d, hgd, hd⟩ := exists_doubleJump_eq h
  refine ⟨d, hgd, le_antisymm ?_ ?_⟩
  · exact sup_le (hd.symm ▸ le_sup_left) ((le_jump d).trans (le_jump (jump d)))
  · rw [hd]
    exact sup_le_sup_left hgd a

/-- A degree below `x′` cannot join any extension of `x` to its double jump. -/
theorem sup_ne_doubleJump_of_le_jump {a x g : ClassicalDegree}
    (ha : a ≤ jump x) (hx : x ≤ g) : a ⊔ g ≠ jump (jump g) := by
  intro h
  have hle : a ⊔ g ≤ jump g := sup_le (ha.trans (jump_mono hx)) (le_jump g)
  exact (lt_jump (jump g)).not_ge (h ▸ hle)

end TuringJump.ClassicalDegree
