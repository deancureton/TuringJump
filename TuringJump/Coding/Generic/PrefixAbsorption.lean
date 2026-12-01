module

public import TuringJump.Coding.Binary.PrefixDegree
public import TuringJump.Coding.Clocks.OrdinaryGrowth

/-! Actual tail inverses and absorption of a prescribed generic cylinder. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric
open Forcing

/-- Delete the prescribed number of bits from an actual set. -/
def dropSet (p : List Bool) (K : Set ℕ) : Set ℕ := {n | p.length + n ∈ K}


theorem prependSet_dropSet (p : List Bool) (K : Set ℕ)
    (hp : InitialSegment p (setReal K)) : prependSet p (dropSet p K) = K := by
  classical
  ext n
  by_cases hn : n < p.length
  · have he := hp n hn
    simp only [prependSet, Set.mem_ofPred_eq, dite_eq_left hn]
    rw [he]
    simp [setReal]
  · simp [prependSet, hn, dropSet, setReal, Nat.add_sub_of_le (by omega : p.length ≤ n)]

theorem initialSegment_prependSet (p : List Bool) (H : Set ℕ) :
    InitialSegment p (setReal (prependSet p H)) := by
  intro n hn
  simp [hn]

theorem initialSegment_append_prependSet_iff (p w : List Bool) (H : Set ℕ) :
    InitialSegment (p ++ w) (setReal (prependSet p H)) ↔ InitialSegment w (setReal H) := by
  constructor
  · intro h n hn
    have he := h (p.length+n) (by simp; omega)
    simpa using he
  · intro h n hn
    by_cases hp : n < p.length
    · simp [hp, List.getElem_append_left hp]
    · have hw : n-p.length < w.length := by simp only [List.length_append] at hn; omega
      simpa [hp, List.getElem_append_right (by omega : p.length ≤ n)] using h (n-p.length) hw

theorem meets_prefixPullback_of_prepend (p : List Bool) (H : Set ℕ)
    {D : Set (List Bool)} (ho : Open D) (h : Meets (prependSet p H) D) :
    Meets H (prefixPullback p D) := by
  obtain ⟨k,hk⟩ := h
  have he := ho ((realPrefix_initialSegment (setReal (prependSet p H)) k).prefix_realPrefix
    (by simp : (realPrefix (setReal (prependSet p H)) k).length ≤ p.length+k)) hk
  exact ⟨k,by simpa only [realPrefix_prependSet, prefixPullback, Set.mem_ofPred_eq] using he⟩


end TuringJump.Coding.BinaryGeneric
