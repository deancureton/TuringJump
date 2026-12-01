module

public import TuringJump.Degrees.Classical
public import TuringJump.Computability.Jump

/-! The unconditional jump operation on classical set degrees. -/

@[expose] public section

namespace TuringJump.ClassicalDegree

/-- The jump descends to classical degrees by the actual index translation. -/
def jump : ClassicalDegree → ClassicalDegree :=
  Quotient.map setJump (fun _ _ h => ⟨h.1.jump, h.2.jump⟩)

@[simp] theorem jump_ofSet (A : Set ℕ) : jump (ofSet A) = ofSet (setJump A) := rfl

theorem jump_mono : Monotone jump := by
  intro a b
  exact Quotient.inductionOn₂ a b fun _ _ h => h.jump

theorem le_jump (a : ClassicalDegree) : a ≤ jump a :=
  Quotient.inductionOn a setReducible_jump

theorem jump_not_le (a : ClassicalDegree) : ¬ jump a ≤ a :=
  Quotient.inductionOn a setJump_not_reducible

/-- Each degree is strictly below its own jump. This does not assert strict
monotonicity between different degrees. -/
theorem lt_jump (a : ClassicalDegree) : a < jump a :=
  lt_iff_le_not_ge.mpr ⟨le_jump a, jump_not_le a⟩

@[simp] theorem jump_ne_self (a : ClassicalDegree) : jump a ≠ a := (lt_jump a).ne'

/-- The concrete jump regarded as an order-preserving map. -/
def jumpOrderHom : ClassicalDegree →o ClassicalDegree := ⟨jump, jump_mono⟩

end TuringJump.ClassicalDegree
