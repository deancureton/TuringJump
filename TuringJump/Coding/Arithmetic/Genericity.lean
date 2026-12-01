module

public import TuringJump.Coding.Binary.DenseRequirements
public import TuringJump.Coding.Index.OrderDecision
public import TuringJump.Cohen.GenericJump

/-! Actual simultaneous Cohen genericity over all finite jumps, together with
any additional countable dense family. -/

@[expose] public section
namespace TuringJump.Coding

/-- This mathematical predicate stores no construction. Actual generics are
constructed below from explicitly indexed dense requirements. -/
def ArithmeticallyCohenGeneric (A G : Set ℕ) : Prop :=
  ∀ n, CohenGeneric (jumpOracle n A) G

/-- Monotonicity of the actual iterated jump, preserving the original bases. -/
theorem setReducible_jumpOracle {A B : Set ℕ} (h : SetReducible A B) (n : ℕ) :
    SetReducible (jumpOracle n A) (jumpOracle n B) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.jump

theorem jumpOracle_add (A : Set ℕ) (m n : ℕ) :
    jumpOracle (m+n) A = jumpOracle m (jumpOracle n A) := by
  induction m with
  | zero => simp [jumpOracle]
  | succ m ih => simpa only [Nat.succ_add, jumpOracle] using congrArg setJump ih

/-- Lowering the base transports every finite-level genericity requirement. -/
theorem ArithmeticallyCohenGeneric.of_setReducible {A B G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric B G) (h : SetReducible A B) :
    ArithmeticallyCohenGeneric A G :=
  fun n => (hG n).of_setReducible (setReducible_jumpOracle h n)


namespace BinaryGeneric

def arithmeticRequirement (A : Set ℕ) (n : ℕ) : Set (List Bool) :=
  cohenRequirement (jumpOracle n.unpair.1 A) n.unpair.2

theorem arithmeticGeneric_of_meets (A G : Set ℕ)
    (hG : ∀ n, Meets G (arithmeticRequirement A n)) : ArithmeticallyCohenGeneric A G := by
  intro n
  apply cohenGeneric_of_meets
  intro e
  simpa [arithmeticRequirement] using hG (Nat.pair n e)


end BinaryGeneric

theorem ArithmeticallyCohenGeneric.doubleJump_join_equivalent {A G : Set ℕ}
    (hg : ArithmeticallyCohenGeneric A G) :
    SetEquivalent (setJump (setJump (setJoin A G))) (setJoin (setJump (setJump A)) G) :=
  (hg 1).doubleJump_join_equivalent

/-- Every arithmetic generic computes precisely the expected nth joined jump. -/
theorem ArithmeticallyCohenGeneric.iteratedJump_join_equivalent {A G : Set ℕ}
    (hg : ArithmeticallyCohenGeneric A G) (n : ℕ) :
    SetEquivalent (jumpOracle n (setJoin A G)) (setJoin (jumpOracle n A) G) := by
  induction n with
  | zero => exact ⟨SetReducible.refl _,SetReducible.refl _⟩
  | succ n ih =>
    have hgen := (hg n).jump_join_equivalent
    exact ⟨ih.1.jump.trans hgen.1,hgen.2.trans ih.2.jump⟩

end TuringJump.Coding
