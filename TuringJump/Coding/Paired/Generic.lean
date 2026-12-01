module

public import TuringJump.Coding.Paired.Conditions

/-! # Countable generic sequences of actual paired conditions
Only density of the supplied requirements is assumed. No assertion that the
source coding requirements are dense is made here.
-/

@[expose] public section
namespace TuringJump.Coding.PairedCondition

/-- Density uses the stronger-first convention of `Stronger`. -/
def Dense (A : ℕ → Set ℕ) (D : Set PairedCondition) : Prop :=
  ∀ p, ∃ q, Stronger A q p ∧ q ∈ D

theorem exists_step (A : ℕ → Set ℕ) (D : Set PairedCondition)
    (hD : Dense A D) (p : PairedCondition) (n : ℕ) :
    ∃ q, Stronger A q p ∧ q ∈ D ∧ n ≤ q.length ∧ n ≤ q.commitment := by
  obtain ⟨r, hr, hl, hc⟩ := exists_length_commitment_extension A p n n
  obtain ⟨q, hq, hmem⟩ := hD r
  exact ⟨q, stronger_trans A hq hr, hmem, hl.trans hq.choose,
    hc.trans hq.choose_spec.2.2.1⟩

/-- A chosen descending sequence, starting at the actual empty condition. -/
noncomputable def genericSequence (A : ℕ → Set ℕ) (D : ℕ → Set PairedCondition)
    (hD : ∀ n, Dense A (D n)) : ℕ → PairedCondition
  | 0 => initial
  | n + 1 => Classical.choose (exists_step A (D n) (hD n)
      (genericSequence A D hD n) (n + 1))

theorem genericSequence_step (A : ℕ → Set ℕ) (D : ℕ → Set PairedCondition)
    (hD : ∀ n, Dense A (D n)) (n : ℕ) :
    Stronger A (genericSequence A D hD (n+1)) (genericSequence A D hD n) ∧
      genericSequence A D hD (n+1) ∈ D n ∧
      n+1 ≤ (genericSequence A D hD (n+1)).length ∧
      n+1 ≤ (genericSequence A D hD (n+1)).commitment :=
  Classical.choose_spec (exists_step A (D n) (hD n)
    (genericSequence A D hD n) (n+1))

/-- Actual realization of a countable list of dense sets, with both bounds. -/
theorem exists_genericSequence (A : ℕ → Set ℕ) (D : ℕ → Set PairedCondition)
    (hD : ∀ n, Dense A (D n)) :
    ∃ p : ℕ → PairedCondition, p 0 = initial ∧
      (∀ n, Stronger A (p (n+1)) (p n)) ∧
      (∀ n, p (n+1) ∈ D n) ∧
      (∀ n, n ≤ (p n).length) ∧ (∀ n, n ≤ (p n).commitment) := by
  refine ⟨genericSequence A D hD, rfl, fun n => (genericSequence_step A D hD n).1,
    fun n => (genericSequence_step A D hD n).2.1, ?_, ?_⟩
  · intro n; cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (genericSequence_step A D hD n).2.2.1
  · intro n; cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (genericSequence_step A D hD n).2.2.2

section Unions
variable {A : ℕ → Set ℕ} (p : ℕ → PairedCondition)
  (hstep : ∀ n, Stronger A (p (n+1)) (p n))
  (hlen : ∀ n, n ≤ (p n).length)

include hstep in
theorem sequence_stronger {s t : ℕ} (h : s ≤ t) : Stronger A (p t) (p s) := by
  induction t, h using Nat.le_induction with
  | base => exact stronger_refl A _
  | succ t h ih => exact stronger_trans A (hstep t) ih

/-- Each coordinate is assigned at the explicit stage n+1. -/
def leftUnion (n : ℕ) : Bool := (p (n+1)).left ⟨n, lt_of_lt_of_le (by omega) (hlen _)⟩

def rightUnion (n : ℕ) : Bool := (p (n+1)).right ⟨n, lt_of_lt_of_le (by omega) (hlen _)⟩

include hstep in
theorem leftUnion_prefix (s : ℕ) (i : Fin (p s).length) :
    leftUnion p hlen i = (p s).left i := by
  let t := max s (i.val+1)
  have hs := sequence_stronger p hstep (Nat.le_max_left s (i.val+1))
  have hi := sequence_stronger p hstep (Nat.le_max_right s (i.val+1))
  exact (hi.choose_spec.1 ⟨i, lt_of_lt_of_le (by omega) (hlen _)⟩).symm.trans
    (hs.choose_spec.1 i)

include hstep in
theorem rightUnion_prefix (s : ℕ) (i : Fin (p s).length) :
    rightUnion p hlen i = (p s).right i := by
  have hs := sequence_stronger p hstep (Nat.le_max_left s (i.val+1))
  have hi := sequence_stronger p hstep (Nat.le_max_right s (i.val+1))
  exact (hi.choose_spec.2.1 ⟨i, lt_of_lt_of_le (by omega) (hlen _)⟩).symm.trans
    (hs.choose_spec.2.1 i)

include hstep in
/-- All committed tail bits of the two total unions agree. -/
theorem union_committed (s k a : ℕ) (hk : k < (p s).commitment)
    (ha : a ∈ A k) (hbound : (p s).length ≤ Nat.pair k a) :
    leftUnion p hlen (Nat.pair k a) = rightUnion p hlen (Nat.pair k a) := by
  let t := max s (Nat.pair k a+1)
  have hs := sequence_stronger p hstep (Nat.le_max_left s (Nat.pair k a+1))
  have ht : Nat.pair k a < (p t).length :=
    lt_of_lt_of_le (by omega) ((Nat.le_max_right _ _).trans (hlen t))
  exact (leftUnion_prefix p hstep hlen t ⟨_, ht⟩).trans
    ((hs.choose_spec.2.2.2 k a hk ha hbound ht).trans
      (rightUnion_prefix p hstep hlen t ⟨_, ht⟩).symm)

end Unions
end TuringJump.Coding.PairedCondition
