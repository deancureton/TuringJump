module

public import TuringJump.Cohen.Removal

/-! # Actual recovery in the nonsplitting branch of paired coding

The input is a genuine nonsplitting finite cylinder for one computation,
not an assumed recovery operation. Searching its finite computations
constructs the reduction. Existence of this branch versus persistent
splitting/partiality is a separate forcing argument.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding

open Forcing Inversion

/-- All convergent finite computations above the cylinder agree at each input. -/
def NoSplit (Y : Set ℕ) (c : RelativeCode) (σ : List Bool) : Prop :=
  ∀ τ ρ : List Bool, σ <+: τ → σ <+: ρ → ∀ n y z,
    y ∈ c.eval (partialJoinOracle Y τ) n →
    z ∈ c.eval (partialJoinOracle Y ρ) n → y = z

/-- A total computation on any actual path through a nonsplitting cylinder is
computed in Y alone, by the actual finite-extension search. -/
theorem setReducible_of_noSplit (X Y G : Set ℕ) (c : RelativeCode)
    (hc : c.eval (oracle (setJoin Y G)) = oracle X)
    (σ : List Bool) (hσ : InitialSegment σ (setReal G))
    (hno : NoSplit Y c σ) : SetReducible X Y := by
  apply setReducible_of_correct_extensions X Y G c hc σ hσ
  intro τ hτ n y hy
  have hz : characteristic X n ∈ c.eval (oracle (setJoin Y G)) n := by
    rw [hc]
    exact Part.mem_some _
  obtain ⟨k, hk, hr⟩ := eval_finite_prefix_beyond Y G c hz σ.length
  exact hno τ (realPrefix (setReal G) k) hτ (hσ.prefix_realPrefix hk)
    n y (characteristic X n) hy hr

end TuringJump.Coding
