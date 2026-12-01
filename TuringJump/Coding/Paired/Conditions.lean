module

public import Mathlib.Tactic

/-! # Actual paired coding conditions
Finite binary words are functions on `Fin length`. Only newly assigned positions
in previously committed columns are constrained by strengthening.
-/

@[expose] public section
namespace TuringJump.Coding

structure PairedCondition where
  length : ℕ
  left : Fin length → Bool
  right : Fin length → Bool
  commitment : ℕ

namespace PairedCondition

/-- Stronger conditions extend both words and respect the old commitments. -/
def Stronger (A : ℕ → Set ℕ) (q p : PairedCondition) : Prop :=
  ∃ h : p.length ≤ q.length,
    (∀ i : Fin p.length, q.left ⟨i, lt_of_lt_of_le i.isLt h⟩ = p.left i) ∧
    (∀ i : Fin p.length, q.right ⟨i, lt_of_lt_of_le i.isLt h⟩ = p.right i) ∧
    p.commitment ≤ q.commitment ∧
    ∀ k a, k < p.commitment → a ∈ A k → p.length ≤ Nat.pair k a →
      ∀ hi : Nat.pair k a < q.length,
        q.left ⟨Nat.pair k a, hi⟩ = q.right ⟨Nat.pair k a, hi⟩

theorem stronger_refl (A : ℕ → Set ℕ) (p : PairedCondition) : Stronger A p p := by
  refine ⟨le_rfl, ?_, ?_, le_rfl, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro k a hk ha hlo hhi; omega

theorem stronger_trans (A : ℕ → Set ℕ) {r q p : PairedCondition}
    (hr : Stronger A r q) (hq : Stronger A q p) : Stronger A r p := by
  rcases hr with ⟨hrl, hrlft, hrrgt, hrc, hra⟩
  rcases hq with ⟨hql, hqlft, hqrgt, hqc, hqa⟩
  refine ⟨hql.trans hrl, ?_, ?_, hqc.trans hrc, ?_⟩
  · intro i
    exact (hrlft ⟨i, lt_of_lt_of_le i.isLt hql⟩).trans (hqlft i)
  · intro i
    exact (hrrgt ⟨i, lt_of_lt_of_le i.isLt hql⟩).trans (hqrgt i)
  · intro k a hk ha hlo hi
    by_cases hmid : Nat.pair k a < q.length
    · exact (hrlft ⟨_, hmid⟩).trans ((hqa k a hk ha hlo hmid).trans
        (hrrgt ⟨_, hmid⟩).symm)
    · exact hra k a (lt_of_lt_of_le hk hqc) ha (by omega) hi


def initial : PairedCondition := ⟨0, Fin.elim0, Fin.elim0, 0⟩


/-- Every prescribed extension of the left word lifts to a genuine condition.
The use of A here is classical existence, with no effective oracle claim. -/
noncomputable def extendLeft (A : ℕ → Set ℕ) (p : PairedCondition)
    (n : ℕ) (_h : p.length ≤ n) (τ : Fin n → Bool) : PairedCondition := by
  classical
  exact ⟨n, τ, fun i => if hi : i.val < p.length then p.right ⟨i, hi⟩
    else if (Nat.unpair i.val).1 < p.commitment ∧
      (Nat.unpair i.val).2 ∈ A (Nat.unpair i.val).1 then τ i else false,
    p.commitment⟩

theorem extendLeft_stronger (A : ℕ → Set ℕ) (p : PairedCondition)
    (n : ℕ) (h : p.length ≤ n) (τ : Fin n → Bool)
    (hτ : ∀ i : Fin p.length, τ ⟨i, lt_of_lt_of_le i.isLt h⟩ = p.left i) :
    Stronger A (extendLeft A p n h τ) p := by
  classical
  refine ⟨h, hτ, ?_, le_rfl, ?_⟩
  · intro i
    simp [extendLeft, i.isLt]
  · intro k a hk ha hlo hi
    simp [extendLeft, show ¬Nat.pair k a < p.length by omega, hk, ha]

/-- Arbitrarily large commitments require no change to the words. -/
def commit (p : PairedCondition) (t : ℕ) : PairedCondition :=
  { p with commitment := max p.commitment t }

theorem commit_stronger (A : ℕ → Set ℕ) (p : PairedCondition) (t : ℕ) :
    Stronger A (commit p t) p := by
  refine ⟨le_rfl, ?_, ?_, Nat.le_max_left _ _, ?_⟩
  · intro i; rfl
  · intro i; rfl
  · intro k a hk ha hlo hi; exact (Nat.not_lt_of_ge hlo hi).elim

/-- Exchange the two coordinates. -/
def swap (p : PairedCondition) : PairedCondition :=
  ⟨p.length, p.right, p.left, p.commitment⟩


theorem swap_stronger (A : ℕ → Set ℕ) {q p : PairedCondition}
    (h : Stronger A q p) : Stronger A q.swap p.swap := by
  rcases h with ⟨hl, hleft, hright, hc, ha⟩
  refine ⟨hl, hright, hleft, hc, ?_⟩
  intro k a hk ha' hlo hi
  exact (ha k a hk ha' hlo hi).symm

noncomputable def extendRight (A : ℕ → Set ℕ) (p : PairedCondition)
    (n : ℕ) (h : p.length ≤ n) (τ : Fin n → Bool) : PairedCondition :=
  (extendLeft A p.swap n h τ).swap

theorem extendRight_stronger (A : ℕ → Set ℕ) (p : PairedCondition)
    (n : ℕ) (h : p.length ≤ n) (τ : Fin n → Bool)
    (hτ : ∀ i : Fin p.length, τ ⟨i, lt_of_lt_of_le i.isLt h⟩ = p.right i) :
    Stronger A (extendRight A p n h τ) p :=
  swap_stronger A (extendLeft_stronger A p.swap n h τ hτ)


/-- Length can increase to any prescribed larger value, without new commitments. -/
theorem exists_length_extension (A : ℕ → Set ℕ) (p : PairedCondition)
    (n : ℕ) (h : p.length ≤ n) :
    ∃ q, Stronger A q p ∧ q.length = n ∧ q.commitment = p.commitment := by
  let τ : Fin n → Bool := fun i => if hi : i.val < p.length then p.left ⟨i, hi⟩ else false
  refine ⟨extendLeft A p n h τ, extendLeft_stronger A p n h τ ?_, rfl, rfl⟩
  intro i
  simp [τ, i.isLt]

/-- Both basic unbounded requirements can be met together. -/
theorem exists_length_commitment_extension (A : ℕ → Set ℕ) (p : PairedCondition)
    (n t : ℕ) : ∃ q, Stronger A q p ∧ n ≤ q.length ∧ t ≤ q.commitment := by
  obtain ⟨q, hq, hl, hc⟩ := exists_length_extension A p (max p.length n)
    (Nat.le_max_left _ _)
  refine ⟨commit q t, stronger_trans A (commit_stronger A q t) hq, ?_, ?_⟩
  · change n ≤ q.length
    rw [hl]
    exact Nat.le_max_right _ _
  · exact Nat.le_max_right _ _

end PairedCondition
end TuringJump.Coding
