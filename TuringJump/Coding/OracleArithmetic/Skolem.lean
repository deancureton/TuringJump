module

public import TuringJump.Coding.OracleStandard.Arithmetic
public import Mathlib.Data.Fin.Tuple.Take
public import TuringJump.Computability.CodableQuantifierJump
public import TuringJump.Coding.Index.OrderDecision

/-! Effective guarded least search used in original arithmetic Skolemization. -/
@[expose] public section
namespace TuringJump.Coding.OracleArithmetic.Standard.FirstOrder
open scoped Classical


/-- A finite common bound can be enlarged without changing a computed map. -/
theorem setReducible_jumpOracle_mono (B : Set ℕ) {r s : ℕ} (h : r ≤ s) :
    SetReducible (jumpOracle r B) (jumpOracle s B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact SetReducible.refl _
  | succ k ih => exact (ih (by omega)).trans (setReducible_jump _)

end TuringJump.Coding.OracleArithmetic.Standard.FirstOrder
