module

public import TuringJump.Forcing.ScheduleTruth

/-! # Read the actual double jump from the recorded functional output -/

@[expose] public section

namespace TuringJump.Forcing

/-- Actual stage decisions and their recorded output values compute the double
jump of the joined code. No genericity principle is a hypothesis. -/
theorem doubleJump_reducible_of_stage_records (X A : Set Nat) (p : Nat → Condition)
    (hp : ∀ n, p (n+1) ≤ p n) (bit : Nat → Bool)
    (heval : ∀ n, (Condition.sequenceUnion p hp).Evaluates (characteristicReal A) n (bit n))
    (hstage : ∀ i,
      (bit i = true → ∃ m, ForcesPiOne (p (i+1))
        (fun n => .neg (RelativeSchedule.body X i m n))) ∧
      (bit i = false → ForcesPiTwo (p (i+1)) (RelativeSchedule.body X i))) :
    SetReducible (setJump (setJump (setJoin X (Condition.sequenceUnion p hp).functionalCode)))
      (setJoin (Condition.sequenceUnion p hp).functionalCode A) := by
  let F := Condition.sequenceUnion p hp
  have hpre : SetReducible (setJump (setJump (setJoin X F.functionalCode))) (F.outputSet A) := by
    apply SetReducible.of_computable_preimage
      (f := fun e : Nat => 3 * e) (Primrec.nat_mul.comp (.const 3) Primrec.id).to_comp
    intro e
    rw [RelativeSchedule.mem_doubleJump_iff_bit X p hp bit hstage e]
    constructor
    · intro hbit
      change F.Evaluates (characteristicReal A) (3*e) true
      have hh := heval (3*e)
      rw [hbit] at hh
      exact hh
    · intro houtput
      exact F.evaluates_unique (heval (3*e)) houtput
  exact SetReducible.trans hpre (F.outputSet_reducible A (fun n => ⟨bit n,heval n⟩))

end TuringJump.Forcing
