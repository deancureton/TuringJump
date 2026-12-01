module

public import TuringJump.Coding.ArithmeticCohen.FiberDecision
public import TuringJump.Coding.Arithmetic.ProductGeneric

/-! Actual arithmetic-generic completions of an unchanged original source real. These are ordinary
countable requirement constructions, not full-universe generic extensions or automorphism descent.
-/

@[expose] public section
namespace TuringJump.Coding
open Forcing CohenInsertion

/-- Original arithmetic genericity meets all finite source projections. Every
membership test is constructed in a specified actual finite jump. -/
theorem ArithmeticallyCohenGeneric.meets_arithmetic_sourceRequirements
    {A Y : Set ℕ} (hY : ArithmeticallyCohenGeneric A Y) :
    ∀ i, BinaryGeneric.Meets Y (BinaryGeneric.sourceRequirements (BinaryGeneric.arithmeticRequirement A) i) := by
  classical
  intro i
  let n := i.unpair.1
  let v := (decodeList (α := Bool)) i.unpair.2
  obtain ⟨d,hd,ht⟩ := BinaryGeneric.exists_arithmetic_sourceRequirement_decider A n v
  have hd' : ComputableIn {oracle (jumpOracle (n.unpair.1+3) A)}
      (fun s : List Bool => decide (s ∈ BinaryGeneric.sourceRequirement (BinaryGeneric.arithmeticRequirement A n) v)) := by
    apply hd.of_eq
    intro s
    apply congrArg Part.some
    exact Bool.eq_iff_iff.mpr ((ht s).trans (by simp))
  exact BinaryGeneric.CohenGeneric.meets_computable_dense (hY (n.unpair.1+3))
    (BinaryGeneric.sourceRequirement (BinaryGeneric.arithmeticRequirement A n) v)
    (BinaryGeneric.sourceRequirement_dense (BinaryGeneric.wordDecision_dense _) v) hd'

/-- Arbitrary countable dense open mask requirements can be met while retaining both original
arithmetic genericities and the same source Y. -/
theorem ArithmeticallyCohenGeneric.exists_join_fiber_meeting
    {A Y : Set ℕ} (hY : ArithmeticallyCohenGeneric A Y) (start : List Bool)
    (B : ℕ → Set (List Bool))
    (hd : ∀ n, BinaryGeneric.Dense (B n)) (ho : ∀ n, BinaryGeneric.Open (B n)) :
    ∃ M : Set ℕ, InitialSegment start (setReal M) ∧
      ArithmeticallyCohenGeneric A (setJoin Y M) ∧
      ArithmeticallyCohenGeneric (setJoin A Y) M ∧
      ∀ n, BinaryGeneric.Meets M (B n) := by
  let Q : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then B n.div2 else BinaryGeneric.arithmeticRequirement (setJoin A Y) n.div2
  have hqd (n : ℕ) : BinaryGeneric.Dense (Q n) := by
    dsimp [Q]
    cases n.bodd
    · exact BinaryGeneric.wordDecision_dense _
    · exact hd _
  have hqo (n : ℕ) : BinaryGeneric.Open (Q n) := by
    dsimp [Q]
    cases n.bodd
    · exact BinaryGeneric.wordDecision_open _
    · exact ho _
  obtain ⟨M,hstart,hM,_,hJoin⟩ := BinaryGeneric.exists_generic_mask_extending start
    (BinaryGeneric.arithmeticRequirement A) Q Y hY.meets_arithmetic_sourceRequirements
    (fun _ => BinaryGeneric.wordDecision_open _) hqd hqo
  refine ⟨M,hstart,BinaryGeneric.arithmeticGeneric_of_meets A (setJoin Y M) hJoin,?_,?_⟩
  · apply BinaryGeneric.arithmeticGeneric_of_meets (setJoin A Y) M
    intro n
    simpa [Q] using hM (Nat.bit false n)
  · intro n
    simpa [Q] using hM (Nat.bit true n)


end TuringJump.Coding
