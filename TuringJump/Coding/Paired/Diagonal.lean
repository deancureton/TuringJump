module

public import TuringJump.Coding.Columns.CommonColumns

/-! # Diagonal requirements for every fixed column tail
All natural tail bounds are scheduled, so the tail chosen at a commitment
stage is fixed while every oracle program is diagonalized against it.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.PairedCondition

/-- A natural value for a binary word entry. -/
def diagonalBit (b : Bool) : ℕ := if b = true then 1 else 0

/-- Location of input n in the fixed k,L column tail. -/
noncomputable def diagonalLocation {B : Set ℕ} (hB : B.Infinite) (k L n : ℕ) : ℕ :=
  Nat.pair k (tailEnum hB k L n)

/-- A partial candidate either diverges, or disagrees with an assigned bit. -/
def diagonalRequirement (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (k L e : ℕ) : Set PairedCondition :=
  {p | (∃ n, ¬ (RelativeCode.evalNat (oracle (A k)) e n).Dom) ∨
    ∃ n y, y ∈ RelativeCode.evalNat (oracle (A k)) e n ∧
      ∃ hi : diagonalLocation (hA k) k L n < p.length,
        diagonalBit (p.left ⟨_, hi⟩) ≠ y}


theorem diagonalRequirement_dense (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (k L e : ℕ) : Dense A (diagonalRequirement A hA k L e) := by
  classical
  intro p
  by_cases hd : ∃ n, ¬ (RelativeCode.evalNat (oracle (A k)) e n).Dom
  · exact ⟨p, stronger_refl A p, Or.inl hd⟩
  have ht : ∀ n, (RelativeCode.evalNat (oracle (A k)) e n).Dom := by
    simpa only [not_exists, not_not] using hd
  let n := p.length
  let loc := diagonalLocation (hA k) k L n
  have hfresh : p.length ≤ loc :=
    ((tailEnum_strictMono (hA k) k L).id_le n).trans (Nat.right_le_pair k _)
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (ht n)
  let τ : Fin (loc+1) → Bool := fun i =>
    if hi : i.val < p.length then p.left ⟨i, hi⟩ else decide (y = 0)
  have hτ : ∀ i : Fin p.length,
      τ ⟨i, lt_of_lt_of_le i.isLt (by omega : p.length ≤ loc+1)⟩ = p.left i := by
    intro i; simp [τ, i.isLt]
  refine ⟨extendLeft A p (loc+1) (by omega) τ,
    extendLeft_stronger A p (loc+1) (by omega) τ hτ,
    Or.inr ⟨n, y, hy, (by change loc < loc+1; omega), ?_⟩⟩
  change diagonalBit (τ ⟨loc, by omega⟩) ≠ y
  simp only [τ, show ¬ loc < p.length by omega, ↓reduceDIte]
  by_cases hy0 : y = 0
  · simp [hy0, diagonalBit]
  · simp [hy0, diagonalBit, Ne.symm hy0]

/-- A countable family containing every triple of column, tail bound and index. -/
def diagonalFamily (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (i : ℕ) : Set PairedCondition :=
  diagonalRequirement A hA i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2

theorem diagonalFamily_dense (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite)
    (i : ℕ) : Dense A (diagonalFamily A hA i) :=
  diagonalRequirement_dense A hA _ _ _

end TuringJump.Coding.PairedCondition

namespace TuringJump.Coding.PairedCondition

/-- Meeting every index for a fixed tail prevents reduction to its column oracle. -/
theorem columnSet_not_reducible {A : ℕ → Set ℕ} (hA : ∀ k, (A k).Infinite)
    (p : ℕ → PairedCondition) (hstep : ∀ n, Stronger A (p (n+1)) (p n))
    (hlen : ∀ n, n ≤ (p n).length) (k L : ℕ)
    (hmeet : ∀ e, ∃ s, p s ∈ diagonalRequirement A hA k L e) :
    ¬ SetReducible (columnSet (leftGenericSet p hlen) (hA k) k L) (A k) := by
  intro hr
  obtain ⟨e, he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hr
  obtain ⟨s, hs⟩ := hmeet e
  rcases hs with ⟨n, hn⟩ | ⟨n, y, hy, hi, hb⟩
  · exact hn (by rw [he]; exact Part.some_dom _)
  · have hyval : y = characteristic (columnSet (leftGenericSet p hlen) (hA k) k L) n := by
      rw [he] at hy
      exact Part.mem_some_iff.mp hy
    have hbit : diagonalBit ((p s).left ⟨_, hi⟩) =
        characteristic (columnSet (leftGenericSet p hlen) (hA k) k L) n := by
      rw [← leftUnion_prefix p hstep hlen s ⟨_, hi⟩]
      classical
      simp [diagonalBit, characteristic, columnSet, leftGenericSet, diagonalLocation]
    exact hb (hbit.trans hyval.symm)

/-- Actual positive witnesses for every sequence of infinite sets. No antichain
or effective presentation of the sequence is needed for this clause. -/
theorem exists_positive_commonColumns (A : ℕ → Set ℕ) (hA : ∀ k, (A k).Infinite) :
    ∃ G₀ G₁ : Set ℕ, ∀ k, ∃ C : Set ℕ,
      SetReducible C (setJoin G₀ (A k)) ∧
      SetReducible C (setJoin G₁ (A k)) ∧ ¬ SetReducible C (A k) := by
  obtain ⟨p, hzero, hstep, hmeet, hlen, hcommit⟩ :=
    exists_genericSequence A (diagonalFamily A hA) (diagonalFamily_dense A hA)
  refine ⟨leftGenericSet p hlen, rightGenericSet p hlen, fun k =>
    ⟨committedColumn p hlen k (k+1) (hA k), ?_⟩⟩
  have hr := committedColumn_reducible p hstep hlen k (k+1) (hA k)
    (lt_of_lt_of_le (by omega) (hcommit _))
  refine ⟨hr.1, hr.2, columnSet_not_reducible hA p hstep hlen k (p (k+1)).length ?_⟩
  intro e
  refine ⟨Nat.pair k (Nat.pair (p (k+1)).length e)+1, ?_⟩
  simpa only [diagonalFamily, Nat.unpair_pair] using
    hmeet (Nat.pair k (Nat.pair (p (k+1)).length e))

end TuringJump.Coding.PairedCondition
