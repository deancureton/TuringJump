module

public import TuringJump.Coding.PerfectFusion.TupleExtension
public import TuringJump.Computability.Oracle.Finite

/-! Concrete dense product cylinders diagonalizing actual relative programs. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion
open Forcing

/-- Right-nested join of a finite tuple, with empty join the empty set. -/
def finiteTupleJoin : {k : ℕ} → (Fin k → Set ℕ) → Set ℕ
  | 0, _ => ∅
  | k + 1, X => setJoin (X 0) (finiteTupleJoin (fun i : Fin k => X i.succ))

/-- Join only coordinates `1,…,k`; coordinate zero is the diagonal target. -/
def tailTupleJoin {k : ℕ} (X : Fin (k + 1) → Set ℕ) : Set ℕ :=
  finiteTupleJoin (fun i : Fin k => X i.succ)


end TuringJump.Coding.PerfectFusion
