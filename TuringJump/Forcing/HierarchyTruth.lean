module

public import TuringJump.Forcing.Hierarchy
public import TuringJump.Forcing.BooleanTruth

/-!
# Arithmetic truth along explicitly deciding sequences

Every decision below is a witness on the actual descending sequence. No schedule
or generic sequence is constructed here, and the Boolean body families are not
asserted to have effective enumerations.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- First-level forcing is sound along every actual descending sequence. -/
theorem ForcesPiOne.eval_sequenceUnion {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i : ℕ} {body : ℕ → BooleanFormula}
    (h : ForcesPiOne (p i) body) :
    ∀ m, (body m).evalFunctional (Condition.sequenceUnion p hp) = true :=
  fun m => (h m).eval_sequenceUnion hp

/-- A witnessed bounded counterformula gives actual failure of universal truth. -/
theorem Condition.piOne_counter_eval_sequenceUnion {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i : ℕ} {body : ℕ → BooleanFormula}
    (h : ∃ m, ForcesBoolean (p i) (.neg (body m))) :
    ¬ ∀ m, (body m).evalFunctional (sequenceUnion p hp) = true := by
  obtain ⟨m, hm⟩ := h
  intro ht
  have hf := hm.eval_sequenceUnion_neg hp
  rw [ht m] at hf
  contradiction

/-- Explicit first-level decisions give completeness beyond any common stage. -/
theorem Condition.piOne_truth_iff_eventually_forces {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) (body : ℕ → BooleanFormula)
    (hdec : ∃ i, ForcesPiOne (p i) body ∨
      ∃ m, ForcesBoolean (p i) (.neg (body m))) (j : ℕ) :
    (∀ m, (body m).evalFunctional (sequenceUnion p hp) = true) ↔
      ∃ n, j ≤ n ∧ ForcesPiOne (p n) body := by
  constructor
  · intro ht
    obtain ⟨i, hi | hi⟩ := hdec
    · exact ⟨max j i, Nat.le_max_left _ _,
        hi.mono (sequence_le hp (Nat.le_max_right _ _))⟩
    · exact False.elim (piOne_counter_eval_sequenceUnion hp hi ht)
  · rintro ⟨n, _, hn⟩
    exact hn.eval_sequenceUnion hp

/-- A first-level counter to a second-level target falsifies its actual truth. -/
theorem ForcesPiOne.counter_eval_sequenceUnion {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i m : ℕ}
    {body : ℕ → ℕ → BooleanFormula}
    (h : ForcesPiOne (p i) (fun n => .neg (body m n))) :
    ¬ ∀ k, ∃ n, (body k n).evalFunctional (Condition.sequenceUnion p hp) = true := by
  intro ht
  obtain ⟨n, hn⟩ := ht m
  have hf := (h n).eval_sequenceUnion_neg hp
  rw [hn] at hf
  contradiction

/-- Second-level soundness requires actual decisions of each first-level counter.
A counter true in the union is propagated to a common stage with the forcing
hypothesis, where the definition of second-level forcing rules it out. -/
theorem ForcesPiTwo.eval_sequenceUnion {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i : ℕ} {body : ℕ → ℕ → BooleanFormula}
    (h : ForcesPiTwo (p i) body)
    (hdec : ∀ m, ∃ k, ForcesPiOne (p k) (fun n => .neg (body m n)) ∨
      ∃ n, ForcesBoolean (p k) (.neg (.neg (body m n)))) :
    ∀ m, ∃ n, (body m n).evalFunctional (Condition.sequenceUnion p hp) = true := by
  classical
  intro m
  by_contra hn
  have hcounter : ∀ n, (BooleanFormula.neg (body m n)).evalFunctional
      (Condition.sequenceUnion p hp) = true := by
    intro n
    have hf : (body m n).evalFunctional (Condition.sequenceUnion p hp) = false := by
      cases he : (body m n).evalFunctional (Condition.sequenceUnion p hp) with
      | false => rfl
      | true => exact False.elim (hn ⟨n, he⟩)
    change Bool.not ((body m n).evalFunctional _) = true
    simp [hf]
  obtain ⟨k, hik, hk⟩ :=
    (Condition.piOne_truth_iff_eventually_forces hp _ (hdec m) i).mp hcounter
  exact h m (p k) (Condition.sequence_le hp hik) hk

/-- Second-level completeness retains both actual counter decisions and an
actual decision of the target; this theorem does not realize either schedule. -/
theorem Condition.piTwo_truth_iff_eventually_forces {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) (body : ℕ → ℕ → BooleanFormula)
    (hcounter : ∀ m, ∃ k, ForcesPiOne (p k) (fun n => .neg (body m n)) ∨
      ∃ n, ForcesBoolean (p k) (.neg (.neg (body m n))))
    (hdec : ∃ i, ForcesPiTwo (p i) body ∨
      ∃ m, ForcesPiOne (p i) (fun n => .neg (body m n))) (j : ℕ) :
    (∀ m, ∃ n, (body m n).evalFunctional (sequenceUnion p hp) = true) ↔
      ∃ n, j ≤ n ∧ ForcesPiTwo (p n) body := by
  constructor
  · intro ht
    obtain ⟨i, hi | ⟨m, hi⟩⟩ := hdec
    · exact ⟨max j i, Nat.le_max_left _ _,
        hi.mono (sequence_le hp (Nat.le_max_right _ _))⟩
    · exact False.elim (hi.counter_eval_sequenceUnion hp ht)
  · rintro ⟨n, _, hn⟩
    exact hn.eval_sequenceUnion hp hcounter

end TuringJump.Forcing
