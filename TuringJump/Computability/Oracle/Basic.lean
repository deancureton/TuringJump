module

public import Mathlib.Computability.TuringDegree

/-!
# Classical set oracles

Classical sets are represented by total, binary-valued characteristic functions.
Reducibility uses Mathlib's inductive partial-recursive oracle calculus, restricted
on both sides to these oracles. An operational machine equivalence is not asserted here.
-/

@[expose] public section

namespace TuringJump

/-- The characteristic function of a classical set, with membership coded by one. -/
noncomputable def characteristic (A : Set ℕ) (n : ℕ) : ℕ :=
  by classical exact if n ∈ A then 1 else 0

/-- The binary real corresponding to a classical set. -/
noncomputable def setReal (A : Set ℕ) (n : ℕ) : Bool := by
  classical
  exact decide (n ∈ A)

@[simp] theorem setReal_toNat (A : Set ℕ) (n : ℕ) :
    (bif setReal A n then 1 else 0) = characteristic A n := by
  classical
  by_cases h : n ∈ A <;> simp [setReal, characteristic, h]

/-- A set oracle always answers, including negative membership queries. -/
noncomputable def oracle (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (characteristic A n)

@[simp] theorem characteristic_eq_one_iff (A : Set ℕ) (n : ℕ) :
    characteristic A n = 1 ↔ n ∈ A := by
  classical
  simp [characteristic]

@[simp] theorem characteristic_eq_zero_iff (A : Set ℕ) (n : ℕ) :
    characteristic A n = 0 ↔ n ∉ A := by
  classical
  simp [characteristic]


@[simp] theorem oracle_dom (A : Set ℕ) (n : ℕ) : (oracle A n).Dom := trivial

@[simp] theorem mem_oracle_iff (A : Set ℕ) (n k : ℕ) :
    k ∈ oracle A n ↔ k = characteristic A n := by
  simp [oracle]

theorem oracle_injective : Function.Injective oracle := by
  intro A B h
  ext n
  have hn : characteristic A n = characteristic B n := by
    simpa [oracle] using congrFun h n
  rw [← characteristic_eq_one_iff, hn, characteristic_eq_one_iff]

/-- Classical set reducibility in the inductive oracle-recursion model. -/
abbrev SetReducible (A B : Set ℕ) : Prop := TuringReducible (oracle A) (oracle B)

/-- Equivalence of classical set oracles under mutual reducibility. -/
abbrev SetEquivalent (A B : Set ℕ) : Prop := SetReducible A B ∧ SetReducible B A

protected theorem SetReducible.refl (A : Set ℕ) : SetReducible A A :=
  TuringReducible.refl _

theorem SetReducible.trans {A B C : Set ℕ} (h : SetReducible A B)
    (k : SetReducible B C) : SetReducible A C := TuringReducible.trans h k

instance : IsPreorder (Set ℕ) SetReducible where
  refl := SetReducible.refl
  trans _ _ _ := SetReducible.trans

/-- Restriction to total characteristic oracles agrees exactly with `ComputableIn`. -/
theorem setReducible_iff_computableIn (A B : Set ℕ) :
    SetReducible A B ↔ ComputableIn {oracle B} (characteristic A) := Iff.rfl

end TuringJump
