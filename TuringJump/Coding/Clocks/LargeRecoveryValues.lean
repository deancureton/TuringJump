module

public import TuringJump.Coding.Oracle.ComputationTime
public import TuringJump.Coding.Insertion.RecoveryProgram
public import TuringJump.Coding.Clocks.RecoveryRefinement

/-! Totality of recovery computations and generic completions with arbitrarily large recovery times. -/

@[expose] public section

namespace TuringJump.Coding

open ClassicalDegree Forcing BinaryGeneric CohenInsertion

/-- Termination follows from the actual recovery equation. -/
theorem recovery_total (r : RelativeCode) (A B : Set ℕ)
    (hr : r.eval (oracle A) = oracle B) : ∀ n, (r.eval (oracle A) n).Dom := by
  intro n
  rw [hr]
  exact oracle_dom B n


end TuringJump.Coding

set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open Forcing BinaryGeneric CohenInsertion

/-- Failure of a bound gives an actual generic completion and an actual large
value of the uniform clock program; no generic-existence premise is added. -/
theorem exists_large_recovery_time
    (F0 : Set ℕ → Set ℕ) (Q : ℕ → Set (List Bool)) (r : RelativeCode)
    (p : InputConstraint) (n b : ℕ)
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
      p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X))
    (h : ¬ NullRecoveryBound F0 Q r p n b) :
    ∃ X M : Set ℕ, ∃ t : ℕ,
      (∀ k, Meets (setJoin X M) (Q k)) ∧ p.Realizes (setReal X) (setReal M) ∧ b < t ∧
      (RelativeCode.timeCode r).eval
        (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) n = Part.some t := by
  classical
  simp only [NullRecoveryBound,not_forall,not_exists] at h
  obtain ⟨X,M,hQ,hp,hnone⟩ := h
  let A := setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M))
  have hr := hRecover X M hQ hp
  let hc := recovery_total r A (F0 X) hr
  let t := RelativeCode.computationTime r (characteristic A) hc n
  have ht : b < t := by
    by_contra hh
    have hle : t ≤ b := by omega
    exact hnone t ⟨hle,RelativeCode.computationTime_success r (characteristic A) hc n⟩
  exact ⟨X,M,t,hQ,hp,ht,RelativeCode.eval_timeCode r (characteristic A) hc n⟩

end TuringJump.Coding
