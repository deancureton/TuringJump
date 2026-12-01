module

public import TuringJump.Coding.Index.Presentation
public import TuringJump.Degrees.Jump
public import TuringJump.Degrees.Join
public import Mathlib.Order.Ideal

/-! Construct actual original jump ideals from natural-indexed family guards.
No ideal or closure property is assumed as a constructed object. -/

@[expose] public section
namespace TuringJump.ClassicalDegree
open Coding

/-- Every condition quantifies only over natural indices and actual program
indices. The first clause uses every genuine total binary lower computation. -/
def DegreeFamilyJumpIdealData (X : ℕ → Set ℕ) : Prop :=
  (∀ i e, TotalBinary (X i) e →
    ∃ j, ofSet (indexedSet (X i) e) = ofSet (X j)) ∧
  (∀ i j, ∃ k, ofSet (setJoin (X i) (X j)) = ofSet (X k)) ∧
    ∀ i, ∃ j, ofSet (setJump (X i)) = ofSet (X j)

/-- The natural-indexed guards construct an actual nonempty lower/join/jump
ideal, not merely a specification of one. -/
theorem degreeFamilyJumpIdealData_iff (X : ℕ → Set ℕ) :
    DegreeFamilyJumpIdealData X ↔
      ∃ J : Order.Ideal ClassicalDegree,
        Set.range (fun n => ofSet (X n)) = (J : Set ClassicalDegree) ∧
          ∀ x ∈ J, jump x ∈ J := by
  constructor
  · intro h
    let S := Set.range (fun n => ofSet (X n))
    have hlower : IsLowerSet S := by
      intro x y hyx hx
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨Y,hY⟩ : ∃ Y : Set ℕ, ofSet Y = y := Quotient.exists_rep y
      have hred : SetReducible Y (X i) := by
        change ofSet Y ≤ ofSet (X i)
        simpa only [hY] using hyx
      obtain ⟨e,he,hindexed⟩ := exists_totalBinary_index hred
      obtain ⟨j,hj⟩ := h.1 i e he
      exact ⟨j,hj.symm.trans (by rw [hindexed,hY])⟩
    have hsup {x y : ClassicalDegree} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := by
      obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      obtain ⟨k,hk⟩ := h.2.1 i j
      exact ⟨k,hk.symm⟩
    let J : Order.Ideal ClassicalDegree := Order.IsIdeal.toIdeal
      ⟨hlower,⟨ofSet (X 0),Set.mem_range_self 0⟩,
        fun x hx y hy => ⟨x ⊔ y,hsup hx hy,le_sup_left,le_sup_right⟩⟩
    refine ⟨J,rfl,?_⟩
    rintro x ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := h.2.2 i
    exact ⟨j,hj.symm⟩
  · rintro ⟨J,hRange,hJump⟩
    have hmem n : ofSet (X n) ∈ J := by
      change ofSet (X n) ∈ (J : Set ClassicalDegree)
      rw [← hRange]
      exact Set.mem_range_self n
    have hex {x : ClassicalDegree} (hx : x ∈ J) : ∃ n, x = ofSet (X n) := by
      have hh : x ∈ Set.range (fun n => ofSet (X n)) := hRange.symm ▸ hx
      obtain ⟨n,hn⟩ := hh
      exact ⟨n,hn.symm⟩
    refine ⟨?_,?_,?_⟩
    · intro i e he
      exact hex (J.lower (show ofSet (indexedSet (X i) e) ≤ ofSet (X i) from
        indexedSet_reducible _ _ he) (hmem i))
    · intro i j
      exact hex (J.sup_mem (hmem i) (hmem j))
    · intro i
      exact hex (hJump _ (hmem i))

/-- Containment of original degree ranges uses only natural-name equalities. -/
def DegreeFamilyContains (U X : ℕ → Set ℕ) : Prop :=
  ∀ i, ∃ j, ofSet (U i) = ofSet (X j)

end TuringJump.ClassicalDegree
