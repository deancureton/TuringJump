module

public import TuringJump.Forcing.BooleanPrefixes
public import TuringJump.Computability.Oracle.Finite

/-! Finite covers preserve an unbounded fiber, with witnesses in the original domain. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing

/-- One member of a finite cover retains arbitrarily large values of the original function. -/
theorem exists_unbounded_finite_cover {α ι : Type*} (s : Finset ι)
    (E : Set α) (f : α → ℕ) (C : ι → α → Prop)
    (hcover : ∀ x ∈ E, ∃ i ∈ s, C i x)
    (hunbounded : ∀ b, ∃ x ∈ E, b < f x) :
    ∃ i ∈ s, ∀ b, ∃ x ∈ E, C i x ∧ b < f x := by
  classical
  by_contra h
  push Not at h
  have hb : ∀ i, ∃ b, i ∈ s → ∀ x ∈ E, C i x → f x ≤ b := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨b, hb⟩ := h i hi
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun his => (hi his).elim⟩
  choose bound hbound using hb
  obtain ⟨x, hx, hlarge⟩ := hunbounded (s.sup bound)
  obtain ⟨i, hi, hci⟩ := hcover x hx
  have := (hbound i hi x hx hci).trans (Finset.le_sup hi)
  omega

/-- At every longer ordinary prefix length, an actual extending word retains
unbounded values on the original sets, without any effectiveness assumptions. -/
theorem exists_unbounded_prefix_fiber (E : Set (Set ℕ)) (f : Set ℕ → ℕ)
    (hunbounded : ∀ b, ∃ H ∈ E, b < f H)
    (w : List Bool) (hw : ∀ H ∈ E, InitialSegment w (setReal H))
    (N : ℕ) (hN : w.length ≤ N) :
    ∃ v : List Bool, v.length = N ∧ w <+: v ∧
      ∀ b, ∃ H ∈ E, InitialSegment v (setReal H) ∧ b < f H := by
  classical
  obtain ⟨v, hv, hu⟩ := exists_unbounded_finite_cover (wordsBoolB N).toFinset E f
    (fun v H => InitialSegment v (setReal H)) (by
      intro H hH
      exact ⟨realPrefix (setReal H) N, by simp, realPrefix_initialSegment _ _⟩)
    hunbounded
  have hvlen : v.length = N := (mem_wordsBoolB N v).mp (List.mem_toFinset.mp hv)
  obtain ⟨H, hH, hvH, _⟩ := hu 0
  refine ⟨v, hvlen, ?_, hu⟩
  apply List.prefix_iff_getElem.mpr
  refine ⟨by omega, ?_⟩
  intro i hi
  exact (hw H hH i hi).trans (hvH i (by omega)).symm

end TuringJump.Coding
