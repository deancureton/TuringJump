module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.List.GetD

/-! Primitive recursive relations on finite lists. -/

@[expose] public section

namespace Primrec

/-- The prefix relation on lists over a primitive codable type is primitive recursive. -/
theorem list_prefix {α : Type*} [Primcodable α] :
    PrimrecRel (fun s t : List α => s <+: t) := by
  apply (Primrec.eq.comp Primrec.fst
    (Primrec.list_take.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
  intro p
  exact List.prefix_iff_eq_take.symm

end Primrec

namespace TuringJump

def sequencePrefix {α : Type*} (f : ℕ → α) (n : ℕ) : List α :=
  (List.range n).map f

@[simp] theorem length_sequencePrefix {α : Type*} (f : ℕ → α) (n : ℕ) :
    (sequencePrefix f n).length = n := by simp [sequencePrefix]

theorem sequencePrefix_succ {α : Type*} (f : ℕ → α) (n : ℕ) :
    sequencePrefix f (n + 1) = sequencePrefix f n ++ [f n] := by
  simp [sequencePrefix, List.range_succ]

@[simp] theorem getElem?_sequencePrefix {α : Type*} (f : ℕ → α) (k n : ℕ) :
    (sequencePrefix f k)[n]? = if n < k then some (f n) else none := by
  by_cases h : n < k
  · simp [sequencePrefix, h]
  · have h' : k ≤ n := by omega
    rw [List.getElem?_eq_none (show (sequencePrefix f k).length ≤ n by simpa using h')]
    simp [h]

@[simp] theorem sequencePrefix_getD {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α)
    (hi : i < n) : (sequencePrefix f n).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [sequencePrefix]

theorem take_sequencePrefix {α : Type*} (f : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    (sequencePrefix f n).take m = sequencePrefix f m := by
  simp [sequencePrefix, ← List.map_take, List.take_range, Nat.min_eq_left h]

end TuringJump
