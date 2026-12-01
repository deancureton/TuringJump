module

public import TuringJump.Forcing.RelativeSchedule
public import TuringJump.Forcing.HierarchyTruth

/-! # Truth recovery for the concrete relative schedule

All decisions are hypotheses about the actual descending sequence. This file
constructs neither the sequence nor its deciding stages.
-/

@[expose] public section

namespace TuringJump.Forcing.RelativeSchedule

private theorem counter_eval (X : Set ℕ) (e u m n : ℕ) (v : ℕ → Bool) :
    (body X (3 * Nat.pair e u + 1) m n).eval v =
      (BooleanFormula.neg (body X (3 * e) u m)).eval v := by
  simp [body, FiniteOracleTest.asFormula_eval, BooleanFormula.eval]

/-- The counter column supplies the first-level decisions required for soundness
of every main second-level entry, including the padded negative branch. -/
theorem main_counter_decisions (X : Set ℕ) (p : ℕ → Condition)
    (hstage : ∀ i, (∃ m, ForcesPiOne (p (i + 1))
        (fun n => .neg (body X i m n))) ∨
      ForcesPiTwo (p (i + 1)) (body X i)) (e u : ℕ) :
    ∃ k, ForcesPiOne (p k) (fun n => .neg (body X (3 * e) u n)) ∨
      ∃ n, ForcesBoolean (p k) (.neg (.neg (body X (3 * e) u n))) := by
  let j := 3 * Nat.pair e u + 1
  have heq (m n : ℕ) (v : ℕ → Bool) := counter_eval X e u m n v
  rcases hstage j with ⟨m, hm⟩ | hm
  · refine ⟨j + 1, Or.inr ⟨m, ?_⟩⟩
    intro q hq
    have h := hm 0 q hq
    simpa only [BooleanFormula.evalFinite, BooleanFormula.eval, j,
      heq] using h
  · refine ⟨j + 1, Or.inl ?_⟩
    intro m
    apply (forcesBoolean_iff_no_neg_extension _ _).mpr
    intro q hq hn
    apply hm m q hq
    intro n r hr
    have h := hn r hr
    simpa only [BooleanFormula.evalFinite, BooleanFormula.eval, j,
      heq] using h

/-- Exact agreement of classical set membership and the union code valuation. -/
theorem eval_setReal_functionalCode (φ : BooleanFormula) (F : Functional) :
    φ.eval (setReal F.functionalCode) = φ.evalFunctional F := by
  classical
  rfl

/-- The main schedule bit recovers the actual relative double jump, conditional
only on the stated actual stage forcing witnesses. -/
theorem mem_doubleJump_iff_bit (X : Set ℕ) (p : ℕ → Condition)
    (hp : ∀ n, p (n + 1) ≤ p n) (bit : ℕ → Bool)
    (hstage : ∀ i,
      (bit i = true → ∃ m, ForcesPiOne (p (i + 1))
        (fun n => .neg (body X i m n))) ∧
      (bit i = false → ForcesPiTwo (p (i + 1)) (body X i))) (e : ℕ) :
    e ∈ setJump (setJump (setJoin X (Condition.sequenceUnion p hp).functionalCode)) ↔
      bit (3 * e) = true := by
  classical
  have hdec : ∀ i, (∃ m, ForcesPiOne (p (i + 1))
      (fun n => .neg (body X i m n))) ∨
      ForcesPiTwo (p (i + 1)) (body X i) := by
    intro i
    cases hb : bit i with
    | false => exact Or.inr ((hstage i).2 hb)
    | true => exact Or.inl ((hstage i).1 hb)
  have htruth := not_mem_doubleJump_iff X (Condition.sequenceUnion p hp).functionalCode e
  simp only [eval_setReal_functionalCode] at htruth
  cases hb : bit (3 * e) with
  | false =>
    have ht := ((hstage (3 * e)).2 hb).eval_sequenceUnion hp
      (main_counter_decisions X p hdec e)
    have hn := htruth.mpr ht
    simp [hn]
  | true =>
    obtain ⟨m, hm⟩ := (hstage (3 * e)).1 hb
    have hn := hm.counter_eval_sequenceUnion hp
    have hmem : e ∈ setJump (setJump
        (setJoin X (Condition.sequenceUnion p hp).functionalCode)) := by
      by_contra h
      exact hn (htruth.mp h)
    simp [hmem]

end TuringJump.Forcing.RelativeSchedule
