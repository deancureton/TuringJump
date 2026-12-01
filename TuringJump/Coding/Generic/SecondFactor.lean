module

public import TuringJump.Coding.Binary.FactorRequirements
public import TuringJump.Coding.Arithmetic.Genericity

/-! An actual countable dense family simultaneously enforces arithmetic
genericity over the original base and arbitrary second-factor requirements. -/

@[expose] public section
namespace TuringJump.Coding

open BinaryGeneric CohenInsertion

def arithmeticSecondRequirements (Z : Set ℕ) (D : ℕ → Set (List Bool))
    (n : ℕ) : Set (List Bool) :=
  bif n.bodd then arithmeticRequirement Z n.div2 else oddPullback (evenPullback (D n.div2))

theorem arithmeticSecondRequirements_dense (Z : Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (n : ℕ) : Dense (arithmeticSecondRequirements Z D n) := by
  unfold arithmeticSecondRequirements
  cases n.bodd
  · exact oddPullback_dense (evenPullback_dense (hd _))
  · exact wordDecision_dense _

theorem arithmeticSecondRequirements_open (Z : Set ℕ) (D : ℕ → Set (List Bool))
    (ho : ∀ n, Open (D n)) (n : ℕ) : Open (arithmeticSecondRequirements Z D n) := by
  unfold arithmeticSecondRequirements
  cases n.bodd
  · exact oddPullback_open (evenPullback_open (ho _))
  · exact wordDecision_open _

theorem arithmetic_and_secondFactor_of_meets (Z : Set ℕ) (D : ℕ → Set (List Bool))
    (G : Set ℕ) (hG : ∀ n, Meets G (arithmeticSecondRequirements Z D n)) :
    ArithmeticallyCohenGeneric Z G ∧ ∀ n, Meets (evenPart (oddPart G)) (D n) := by
  constructor
  · apply arithmeticGeneric_of_meets
    intro n
    simpa [arithmeticSecondRequirements] using hG (Nat.bit true n)
  · intro n
    apply meets_evenStream
    apply meets_oddStream
    simpa [arithmeticSecondRequirements] using hG (Nat.bit false n)


end TuringJump.Coding
