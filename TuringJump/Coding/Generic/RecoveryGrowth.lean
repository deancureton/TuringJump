module

public import TuringJump.Coding.Clocks.NullDecision
public import TuringJump.Coding.Clocks.LargeRecoveryValues

/-! Construct local recovery-clock growth on the original generic domain.
The initial generic-input representation program remains an explicit input. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric CohenInsertion

/-- Every aligned original recovery cylinder has an actual null refinement
which fixes all earlier clock values while the selected clock value is
arbitrarily large on actual original generic completions. -/
theorem exists_local_recovery_growth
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
        (RelativeCode.timeCode r).eval
          (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) i = Part.some (v i)) ∧
      ∀ b, ∃ X M : Set ℕ, ∃ z : ℕ,
        (∀ k, Meets (setJoin X M) (Q k)) ∧
        (p.nullExtend t).Realizes (setReal X) (setReal M) ∧ b < z ∧
        (RelativeCode.timeCode r).eval
          (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) n = Part.some z := by
  have hunbound := null_recovery_unbounded_of_representation pi P c r F0 D Q hd ho hEval
    hDegree hqd hqo p hp hGood hRecover
  obtain ⟨n,t,hn,hbounds⟩ := exists_first_null_recovery_unbounded F0 Q r p hunbound
  let q := p.nullExtend t
  have hqp : q.Extends p := p.nullExtend_extends t
  have hqa : q.Aligned := p.nullExtend_aligned hp t
  obtain ⟨u,v,_,hqu,hau,hcompletion,hvalues⟩ :=
    exists_null_clock_decision pi P c r F0 D Q hd ho hEval hDegree hqd hqo q hqa
      (fun X M hQ hreal => hGood X M hQ (hreal.mono hqp))
      (fun X M hQ hreal => hRecover X M hQ (hreal.mono hqp)) n hbounds
  refine ⟨n,t++u,v,?_,?_,?_,?_,?_⟩
  · exact InputConstraint.nullExtend_extends _ _
  · exact InputConstraint.nullExtend_aligned _ hp _
  · simpa only [InputConstraint.nullExtend_append] using hcompletion
  · simpa only [InputConstraint.nullExtend_append] using hvalues
  · intro b
    have hr : ∀ X M, (∀ k, Meets (setJoin X M) (Q k)) →
        (q.nullExtend u).Realizes (setReal X) (setReal M) →
        r.eval (oracle (setJoin (F0 (insertSet X M)) (F0 (insertSet Xᶜ M)))) = oracle (F0 X) := by
      intro X M hQ hreal
      exact hRecover X M hQ ((hreal.mono hqu).mono hqp)
    simpa only [InputConstraint.nullExtend_append] using
      exists_large_recovery_time F0 Q r (q.nullExtend u) n b hr (hn u b)

end TuringJump.Coding
