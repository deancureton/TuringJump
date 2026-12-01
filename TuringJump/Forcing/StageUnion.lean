module

public import TuringJump.Forcing.StageProgram
public import TuringJump.Forcing.CodedUnion

/-! # The realized stage union and its recorded decisions -/

@[expose] public section

namespace TuringJump.Forcing

/-- Fresh axioms at every actual stage force unbounded use lengths. -/
theorem stageProgress_growth {A D : Set Nat}
    {body : Nat × (Nat × Nat) → FiniteOracleTest} {states : Nat → StageState}
    (hprogress : ∀ n, StageProgress A D body n (states n) (states (n+1))) :
    ∀ n, ∃ a ∈ (codedCondition D (states (n+1))).functional.axioms,
      n ≤ a.use.length := by
  intro n
  induction n with
  | zero =>
    obtain ⟨a,ha,_⟩ := (hprogress 0).2.2
    exact ⟨a,ha,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨b,hb,hlen⟩ := ih
    obtain ⟨a,ha,hfresh⟩ := (hprogress (n+1)).2.2
    exact ⟨a,ha,by have := hfresh b hb; omega⟩

/-- The actual constructed union is computable in A joined with B's double jump,
and every coded bit retains its corresponding forcing decision at its stage.
The only hypotheses are those of the deciding-and-coding construction. -/
theorem exists_actual_stage_union (A B : Set Nat)
    (body : Nat × (Nat × Nat) → FiniteOracleTest)
    (hb : ComputableIn {oracle B} body) (hnot : ¬ SetReducible A (setJump B)) :
    ∃ p : Nat → Condition, ∃ hp : ∀ n, p (n+1) ≤ p n, ∃ bit : Nat → Bool,
      SetReducible (Condition.sequenceUnion p hp).functionalCode
        (setJoin A (setJump (setJump B))) ∧
      ∀ n, (Condition.sequenceUnion p hp).Evaluates (characteristicReal A) n (bit n) ∧
        ((bit n = true → ∃ m, ForcesPiOne (p (n+1))
          (fun k => .neg (body (n,(m,k))).asFormula)) ∧
        (bit n = false → ForcesPiTwo (p (n+1))
          (fun m k => (body (n,(m,k))).asFormula))) := by
  classical
  obtain ⟨states,hstates,_,hstage⟩ := exists_stage_trajectory A B body hb hnot
  let p : Nat → Condition := fun n => codedCondition (setJump (setJump B)) (states n)
  have hprogress := fun n => (hstage n).2
  have hp : ∀ n, p (n+1) ≤ p n := fun n => (hprogress n).1
  let bit : Nat → Bool := fun n => Classical.choose (hprogress n).2.1
  have hbit := fun n => Classical.choose_spec (hprogress n).2.1
  refine ⟨p,hp,bit,?_,?_⟩
  · exact Condition.code_reducible_of_stages hp (fun n => (states n).1)
      (computableIn_comp_general Primrec.fst.computableIn hstates)
      (fun _ => rfl) (stageProgress_growth hprogress)
  · intro n
    refine ⟨Condition.evaluates_sequenceUnion_iff.mpr ⟨n+1,(hbit n).1⟩,?_,?_⟩
    · intro ht
      rcases (hbit n).2 with ⟨hf,_⟩ | ⟨_,m,hm⟩
      · have : (true : Bool) = false := ht.symm.trans hf
        cases this
      · exact ⟨m,hm⟩
    · intro hf
      rcases (hbit n).2 with ⟨_,hm⟩ | ⟨ht,_⟩
      · exact hm
      · have : (true : Bool) = false := ht.symm.trans hf
        cases this

end TuringJump.Forcing
