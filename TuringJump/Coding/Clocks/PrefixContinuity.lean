module

public import TuringJump.Coding.Generic.PrefixAbsorption

/-! Finite-prefix continuity is preserved by the actual prefix absorption map. -/

@[expose] public section
namespace TuringJump.Coding.BinaryGeneric
open Forcing

theorem prependSet_initialSegment (p : List Bool) (H K : Set ℕ) (m : ℕ)
    (h : InitialSegment (realPrefix (setReal H) m) (setReal K)) :
    InitialSegment (realPrefix (setReal (prependSet p H)) m) (setReal (prependSet p K)) := by
  intro i hi
  have him : i < m := by simpa only [realPrefix_length] using hi
  simp only [realPrefix,List.getElem_ofFn,setReal_prependSet]
  by_cases hp : i < p.length
  · simp [hp]
  · have hj : i-p.length < m := by omega
    have hh := h (i-p.length) (by simpa only [realPrefix_length] using hj)
    simpa only [realPrefix,List.getElem_ofFn,dite_eq_right hp] using hh

/-- No continuity away from the original domain is needed for absorption. -/
theorem prefix_continuity_prepend (p : List Bool) (E : Set (Set ℕ))
    (f : Set ℕ → ℕ → ℕ)
    (hc : ∀ H ∈ E, ∀ N, ∃ m, ∀ K ∈ E,
      InitialSegment (realPrefix (setReal H) m) (setReal K) → ∀ i < N, f H i = f K i)
    (H : Set ℕ) (hH : prependSet p H ∈ E) (N : ℕ) :
    ∃ m, ∀ K : Set ℕ, prependSet p K ∈ E →
      InitialSegment (realPrefix (setReal H) m) (setReal K) →
      ∀ i < N, f (prependSet p H) i = f (prependSet p K) i := by
  obtain ⟨m,hm⟩ := hc _ hH N
  exact ⟨m,fun K hK hprefix => hm _ hK (prependSet_initialSegment p H K m hprefix)⟩

end TuringJump.Coding.BinaryGeneric
