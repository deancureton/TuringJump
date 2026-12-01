module

public import TuringJump.Coding.Generic.RecoveryClock

/-! The actual increasing image-computable clock inherits the fully constructed
local growth on original generic completions. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric CohenInsertion

theorem exists_local_strict_recovery_growth
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c r : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D Q : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ClassicalDegree.ofSet (F0 Y) = pi (ClassicalDegree.ofSet Y))
    (hqd : ∀ n, Dense (Q n)) (hqo : ∀ n, Open (Q n))
    (p : InputConstraint) (hp : p.Aligned)
    (hGood : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      (∀ k, Meets (insertSet X M) (D k)) ∧ ∀ k, Meets (insertSet Xᶜ M) (D k))
    (hRecover : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) → p.Realizes (setReal X) (setReal M) →
      r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X)) :
    ∃ (n : ℕ) (t : List Bool) (v : ℕ → ℕ),
      (p.nullExtend t).Extends p ∧ (p.nullExtend t).Aligned ∧
      (∃ X M : Set ℕ, (p.nullExtend t).Realizes (setReal X) (setReal M) ∧
        ∀ k, Meets (setJoin X M) (Q k)) ∧
      (∀ X M : Set ℕ, (∀ k, Meets (setJoin X M) (Q k)) →
        (p.nullExtend t).Realizes (setReal X) (setReal M) → ∀ i < n,
        recoveryClock F0 r X M i = v i) ∧
      ∀ b, ∃ X M : Set ℕ, (∀ k, Meets (setJoin X M) (Q k)) ∧
        (p.nullExtend t).Realizes (setReal X) (setReal M) ∧ b < recoveryClock F0 r X M n := by
  obtain ⟨n,t,v,he,ha,hw,hvalues,hlarge⟩ :=
    exists_local_recovery_growth pi P c r F0 D Q hd ho hEval hDegree hqd hqo p hp hGood hRecover
  refine ⟨n,t,shiftedClock (RelativeCode.increasingEnvelope v),he,ha,hw,?_,?_⟩
  · intro X M hQ hreal i hi
    exact recoveryClock_of_initial_values F0 r X M v i
      (fun j hj => hvalues X M hQ hreal j (by omega))
  · intro b
    obtain ⟨X,M,z,hQ,hreal,hz,heval⟩ := hlarge b
    exact ⟨X,M,hQ,hreal,recoveryClock_large_of_eval F0 r X M hz heval⟩

end TuringJump.Coding
