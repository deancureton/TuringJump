module

public import TuringJump.OrderLanguage.DoubleJumpAssignmentCorrectness
public import TuringJump.OrderLanguage.JumpFormula

/-! Shore–Slaman jump definability on the classical set Turing degrees.
The fixed binary formula uses only the order relation and logical equality.
Its correctness has no double-jump, forcing, model or invariance premise. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- A fixed binary formula for the jump. The formula binds the assignment and arithmetic
witnesses and expresses join using order alone. -/
noncomputable def shoreSlamanJumpFormula : Language.order.Formula (Fin 2) :=
  jumpFromDoubleJumpFormula doubleJumpAssignmentFormula

end TuringJump.OrderLanguage


namespace TuringJump.ClassicalDegree
open FirstOrder FirstOrder.Language

/-- The fixed parameter-free pure-order formula defines exactly the graph
whose second degree is the jump of the first. -/
theorem realize_shoreSlamanJumpFormula (v : Fin 2 → ClassicalDegree) :
    OrderLanguage.shoreSlamanJumpFormula.Realize v ↔ v 1 = jump (v 0) :=
  realize_jumpFromDoubleJumpFormula_of_doubleJumpFormula
    OrderLanguage.doubleJumpAssignmentFormula
    OrderLanguage.realize_doubleJumpAssignmentFormula_iff_doubleJump v

/-- A parameter-free first-order definition of the Turing jump, quantified over all
classical set degrees in the pure order structure. -/
theorem shore_slaman_jump_definable :
    ∃ phi : Language.order.Formula (Fin 2),
      ∀ v : Fin 2 → ClassicalDegree, phi.Realize v ↔ v 1 = jump (v 0) :=
  ⟨OrderLanguage.shoreSlamanJumpFormula,realize_shoreSlamanJumpFormula⟩

end TuringJump.ClassicalDegree
