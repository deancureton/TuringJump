module

public import TuringJump.Computability.RelativeCode.Joint
public import TuringJump.Computability.RelativeCode.BoundedEvaluation

/-! # Fixed programs with parameterized partial oracles

Compile the joint oracle routine once, then specialize and substitute its code.
The simulated oracle may diverge at any address, including invalid states.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- An effective family of indices simulates a fixed program with a partial
oracle routine recursive in the base. No totality of that routine is needed. -/
theorem exists_index_simulate_partial (B : Set ℕ) (q : ℕ × ℕ →. ℕ)
    (hq : RecursiveIn {TuringJump.oracle B} q) (c : RelativeCode) :
    ∃ index : ℕ → ℕ, Primrec index ∧ ∀ parameter input,
      evalNat (TuringJump.oracle B) (index parameter) input =
        eval (fun address => q (parameter, address)) c input := by
  -- Composition with unpair explicitly handles the ordinary product encoding.
  have hq' : RecursiveIn {TuringJump.oracle B} (fun n : ℕ => q n.unpair) :=
    recursiveIn_comp hq Primrec.unpair.computableIn
  obtain ⟨d, hd⟩ := (recursiveIn_iff_exists_eval _ _).mp hq'
  let index := fun parameter => substIndex2 (specialize d parameter) (Encodable.encode c)
  refine ⟨index, primrec_substIndex2.comp (primrec_specialize d) (.const _), ?_⟩
  intro parameter input
  have he : evalNat (TuringJump.oracle B) (specialize d parameter) =
      fun address => q (parameter, address) := by
    funext address
    rw [evalNat_specialize, hd]
    simp only [Nat.unpair_pair]
  change evalNat (TuringJump.oracle B)
    (substIndex2 (specialize d parameter) (Encodable.encode c)) input = _
  rw [evalNat_substIndex2, he]
  simp only [evalNat, ofNat_encode]

/-- Joint relative computability of the simulation, even for partial oracle
routines. Uniform evaluation is used only for the total characteristic base. -/
theorem recursiveIn_eval_partial_parameter (B : Set ℕ) (q : ℕ × ℕ →. ℕ)
    (hq : RecursiveIn {TuringJump.oracle B} q) (c : RelativeCode) :
    RecursiveIn {TuringJump.oracle B}
      (fun p : ℕ × ℕ => eval (fun address => q (p.1, address)) c p.2) := by
  obtain ⟨index, hi, he⟩ := exists_index_simulate_partial B q hq c
  have hu := RecursiveIn.iff_nat.mpr
    (evalNat_recursiveIn_uniform (TuringJump.oracle B) (oracle_dom B))
  have hp : Primrec (fun p : ℕ × ℕ => Nat.pair (index p.1) p.2) :=
    Primrec₂.natPair.comp (hi.comp .fst) .snd
  exact (recursiveIn_comp hu hp.computableIn).of_eq fun p => by
    simp only [Nat.unpair_pair]
    exact he p.1 p.2

end TuringJump.RelativeCode
