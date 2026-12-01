module

public import TuringJump.Computability.Oracle.Closure

/-! # Iteration of a partial relative state transition

A state transition may diverge on invalid states. Its iteration is still a
relative partial computation; an actual sequence of successful transitions
suffices to prove total computability on the reachable states.
-/

@[expose] public section

namespace TuringJump

/-- Iterate one partial transition; the first input of the step is the stage. -/
def partialIterate (seed : Nat) (step : Nat →. Nat) (n : Nat) : Part Nat :=
  Nat.rec (motive := fun _ => Part Nat) (Part.some seed)
    (fun i prev => prev.bind (fun state => step (Nat.pair i state))) n

@[simp] theorem partialIterate_zero (seed : Nat) (step : Nat →. Nat) :
    partialIterate seed step 0 = Part.some seed := rfl

@[simp] theorem partialIterate_succ (seed : Nat) (step : Nat →. Nat) (n : Nat) :
    partialIterate seed step (n+1) =
      (partialIterate seed step n).bind (fun state => step (Nat.pair n state)) := rfl

/-- No totality on arbitrary states is required. -/
theorem recursiveIn_partialIterate {O : Set (Nat →. Nat)} (seed : Nat)
    {step : Nat →. Nat} (hs : RecursiveIn O step) :
    RecursiveIn O (partialIterate seed step) := by
  have hg : RecursiveIn O (fun p : Nat => step p.unpair.2) :=
    recursiveIn_comp hs (Primrec.snd.comp Primrec.unpair).computableIn
  have hb : RecursiveIn O (fun _ : Nat => Part.some seed) :=
    (Primrec.const seed).computableIn
  have hr := Nat.RecursiveIn.prec (RecursiveIn.iff_nat.mp hb) (RecursiveIn.iff_nat.mp hg)
  have hp : RecursiveIn O (fun n : Nat => partialIterate seed step n.unpair.2) := by
    apply RecursiveIn.iff_nat.mpr
    exact hr.of_eq (fun n => by simp [partialIterate])
  have harg : Primrec (fun n : Nat => Nat.pair 0 n) := Primrec₂.natPair.comp (.const 0) .id
  simpa only [Nat.unpair_pair] using recursiveIn_comp hp harg.computableIn

/-- Successful transitions identify the actual iteration without choosing a
value of a partial computation at an invalid state. -/
theorem mem_partialIterate (seed : Nat) (step : Nat →. Nat) (states : Nat → Nat)
    (hzero : states 0 = seed)
    (hstep : ∀ n, states (n+1) ∈ step (Nat.pair n (states n))) (n : Nat) :
    states n ∈ partialIterate seed step n := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [partialIterate_succ]
    exact Part.mem_bind_iff.mpr ⟨states n,ih,hstep n⟩

/-- The computability conclusion uses only the actual reachable transitions. -/
theorem computableIn_of_partial_transitions {O : Set (Nat →. Nat)}
    {step : Nat →. Nat} (hs : RecursiveIn O step) (states : Nat → Nat)
    (hstep : ∀ n, states (n+1) ∈ step (Nat.pair n (states n))) :
    ComputableIn O states :=
  (recursiveIn_partialIterate (states 0) hs).of_eq_tot
    (mem_partialIterate (states 0) step states rfl hstep)

/-- Construct the sequence from successful transitions on reachable states.
The relation records the actual witnesses needed by a consuming construction. -/
theorem exists_computable_partial_trajectory {O : Set (Nat →. Nat)}
    {step : Nat →. Nat} (hs : RecursiveIn O step)
    (P : Nat → Nat → Prop) (R : Nat → Nat → Nat → Prop)
    (seed : Nat) (hseed : P 0 seed)
    (hnext : ∀ n s, P n s → ∃ t, t ∈ step (Nat.pair n s) ∧ P (n+1) t ∧ R n s t) :
    ∃ states : Nat → Nat, ComputableIn O states ∧ states 0 = seed ∧
      ∀ n, P n (states n) ∧ states (n+1) ∈ step (Nat.pair n (states n)) ∧
        R n (states n) (states (n+1)) := by
  classical
  let next (n : Nat) (s : {s // P n s}) : {t // P (n+1) t} :=
    ⟨Classical.choose (hnext n s.val s.property),
      (Classical.choose_spec (hnext n s.val s.property)).2.1⟩
  let trajectory : (n : Nat) → {s // P n s} :=
    Nat.rec (motive := fun n => {s // P n s}) ⟨seed,hseed⟩ (fun n s => next n s)
  let states (n : Nat) : Nat := (trajectory n).val
  have hsuccess : ∀ n, states (n+1) ∈ step (Nat.pair n (states n)) ∧
      R n (states n) (states (n+1)) := by
    intro n
    have h := Classical.choose_spec (hnext n (trajectory n).val (trajectory n).property)
    exact ⟨h.1,h.2.2⟩
  refine ⟨states,computableIn_of_partial_transitions hs states (fun n => (hsuccess n).1),rfl,?_⟩
  intro n
  exact ⟨(trajectory n).property,hsuccess n⟩

end TuringJump
