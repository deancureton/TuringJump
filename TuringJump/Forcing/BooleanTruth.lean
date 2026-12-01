module

public import TuringJump.Forcing.Boolean

/-!
# Finite Boolean truth in actual descending unions

Finite support gives eventual agreement with the actual infinite code. Truth completeness assumes
that the given sequence contains a deciding stage.
-/

@[expose] public section

namespace TuringJump.Forcing

/-- Boolean truth in the genuine (possibly infinite) functional code. -/
noncomputable def BooleanFormula.evalFunctional (φ : BooleanFormula) (F : Functional) : Bool := by
  classical
  exact φ.eval (fun n => decide (n ∈ F.functionalCode))

/-- Noncanonical natural codes are false, including in the infinite valuation. -/
theorem BooleanFormula.evalFunctional_atom_of_decode₂_eq_none (F : Functional) (k : ℕ)
    (hk : Encodable.decode₂ Axiom k = none) :
    (BooleanFormula.atom k).evalFunctional F = false := by
  classical
  have hn : k ∉ F.functionalCode := by
    intro h
    obtain ⟨a, _, ha⟩ := (F.mem_functionalCode_iff_decode k).mp h
    rw [hk] at ha
    contradiction
  simp [BooleanFormula.evalFunctional, BooleanFormula.eval, hn]

namespace Condition

private theorem eventually_codeValue_eq (p : ℕ → Condition)
    (hp : ∀ n, p (n + 1) ≤ p n) (k : ℕ) :
    ∃ N, ∀ n, N ≤ n → (p n).functional.codeValue k =
      (by classical exact decide (k ∈ (sequenceUnion p hp).functionalCode)) := by
  classical
  by_cases hk : k ∈ (sequenceUnion p hp).functionalCode
  · have hktrue := hk
    obtain ⟨a, ⟨i, hi⟩, he⟩ := hk
    refine ⟨i, fun n hn => ?_⟩
    simp only [hktrue, decide_true]
    exact (FiniteFunctional.codeValue_eq_true_iff _ _).mpr
      ⟨a, (sequence_le hp hn).inclusion hi, he⟩
  · refine ⟨0, fun n _ => ?_⟩
    have hnone : ¬ ∃ a ∈ (p n).functional.axioms, Encodable.encode a = k := by
      rintro ⟨a, ha, he⟩
      exact hk ⟨a, ⟨n, ha⟩, he⟩
    simp [FiniteFunctional.codeValue, hnone, hk]

/-- A maximum of the finitely many occurrence stages suffices for every atom. -/
theorem eventually_evalFinite_eq_evalFunctional (p : ℕ → Condition)
    (hp : ∀ n, p (n + 1) ≤ p n) (φ : BooleanFormula) :
    ∃ N, ∀ n, N ≤ n →
      φ.evalFinite (p n).functional = φ.evalFunctional (sequenceUnion p hp) := by
  classical
  choose stage hstage using eventually_codeValue_eq p hp
  refine ⟨φ.support.sup stage, fun n hn => ?_⟩
  apply BooleanFormula.eval_eq_of_eq_on_support
  intro k hk
  exact hstage k n (le_trans (Finset.le_sup hk) hn)

end Condition

/-- Forcing at any stage is sound for the actual infinite union. -/
theorem ForcesBoolean.eval_sequenceUnion {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i : ℕ} {φ : BooleanFormula}
    (h : ForcesBoolean (p i) φ) :
    φ.evalFunctional (Condition.sequenceUnion p hp) = true := by
  obtain ⟨N, hN⟩ := Condition.eventually_evalFinite_eq_evalFunctional p hp φ
  exact (hN (max N i) (Nat.le_max_left _ _)).symm.trans
    (h (p (max N i)) (Condition.sequence_le hp (Nat.le_max_right _ _)))

/-- Forced negation gives false in the actual infinite code valuation. -/
theorem ForcesBoolean.eval_sequenceUnion_neg {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) {i : ℕ} {φ : BooleanFormula}
    (h : ForcesBoolean (p i) (.neg φ)) :
    φ.evalFunctional (Condition.sequenceUnion p hp) = false := by
  have hh := h.eval_sequenceUnion hp
  change Bool.not (φ.evalFunctional (Condition.sequenceUnion p hp)) = true at hh
  simpa using hh

/-- Completeness along this sequence requires an actual deciding stage. The
witness can be moved beyond any prescribed stage. -/
theorem Condition.boolean_truth_iff_eventually_forces {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) (φ : BooleanFormula)
    (hdec : ∃ i, ForcesBoolean (p i) φ ∨ ForcesBoolean (p i) (.neg φ)) (j : ℕ) :
    φ.evalFunctional (sequenceUnion p hp) = true ↔
      ∃ n, j ≤ n ∧ ForcesBoolean (p n) φ := by
  constructor
  · intro ht
    obtain ⟨i, hi | hi⟩ := hdec
    · exact ⟨max j i, Nat.le_max_left _ _, hi.mono (sequence_le hp (Nat.le_max_right _ _))⟩
    · have hf := hi.eval_sequenceUnion_neg hp
      rw [ht] at hf
      contradiction
  · rintro ⟨n, _, hn⟩
    exact hn.eval_sequenceUnion hp

/-- The false case of completeness under the same decision hypothesis. -/
theorem Condition.boolean_false_iff_eventually_forces_neg {p : ℕ → Condition}
    (hp : ∀ n, p (n + 1) ≤ p n) (φ : BooleanFormula)
    (hdec : ∃ i, ForcesBoolean (p i) φ ∨ ForcesBoolean (p i) (.neg φ)) (j : ℕ) :
    φ.evalFunctional (sequenceUnion p hp) = false ↔
      ∃ n, j ≤ n ∧ ForcesBoolean (p n) (.neg φ) := by
  constructor
  · intro hf
    obtain ⟨i, hi | hi⟩ := hdec
    · have ht := hi.eval_sequenceUnion hp
      rw [hf] at ht
      contradiction
    · exact ⟨max j i, Nat.le_max_left _ _, hi.mono (sequence_le hp (Nat.le_max_right _ _))⟩
  · rintro ⟨n, _, hn⟩
    exact hn.eval_sequenceUnion_neg hp

end TuringJump.Forcing
