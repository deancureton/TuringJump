module

public import TuringJump.Coding.Clocks.UnboundedRecovery
public import TuringJump.Coding.Insertion.FirstPersistentFailure

/-! Finite refinement to a first persistently unbounded recovery input.
The actual unboundedness is supplied by the representation construction. -/

@[expose] public section
namespace TuringJump.CohenInsertion.InputConstraint


@[simp] theorem nullExtend_append (p : InputConstraint) (t u : List Bool) :
    p.nullExtend (t++u) = (p.nullExtend t).nullExtend u := by
  cases p
  simp only [nullExtend,List.length_append,List.replicate_add,List.append_assoc]

end TuringJump.CohenInsertion.InputConstraint
namespace TuringJump.Coding
open CohenInsertion

/-- A bound persists upon strengthening the original asynchronous condition. -/
theorem NullRecoveryBound.mono {F0 : Set ℕ → Set ℕ} {Q : ℕ → Set (List Bool)}
    {r : RelativeCode} {p q : InputConstraint} {n b : ℕ}
    (h : NullRecoveryBound F0 Q r p n b) (he : q.Extends p) :
    NullRecoveryBound F0 Q r q n b := by
  intro X M hQ hq
  exact h X M hQ (hq.mono he)

/-- Construct a null refinement with bounds on every earlier input while the
first selected input remains unbounded on every further null extension. -/
theorem exists_first_null_recovery_unbounded
    (F0 : Set ℕ → Set ℕ) (Q : ℕ → Set (List Bool)) (r : RelativeCode)
    (p : InputConstraint)
    (h : ∃ n, ∀ t : List Bool, ∀ b, ¬ NullRecoveryBound F0 Q r (p.nullExtend t) n b) :
    ∃ n t, (∀ u : List Bool, ∀ b,
        ¬ NullRecoveryBound F0 Q r ((p.nullExtend t).nullExtend u) n b) ∧
      ∀ i < n, ∃ b, NullRecoveryBound F0 Q r (p.nullExtend t) i b := by
  have hmono : ∀ {t u n b}, t <+: u →
      NullRecoveryBound F0 Q r (p.nullExtend t) n b →
      NullRecoveryBound F0 Q r (p.nullExtend u) n b := by
    intro t u n b htu hb
    obtain ⟨v,rfl⟩ := htu
    rw [InputConstraint.nullExtend_append]
    exact hb.mono (InputConstraint.nullExtend_extends _ _)
  simpa only [InputConstraint.nullExtend_append] using exists_first_persistent_failure
    (fun t n b => NullRecoveryBound F0 Q r (p.nullExtend t) n b) hmono h

end TuringJump.Coding
