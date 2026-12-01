module

public import TuringJump.Degrees.Join

/-! The least classical degree and its computable representatives. -/

@[expose] public section

namespace TuringJump

@[simp] theorem characteristic_empty (n : ℕ) : characteristic ∅ n = 0 := by
  simp [characteristic]

@[simp] theorem oracle_empty : oracle ∅ = fun _ => Part.some 0 := by
  funext n
  simp [oracle]

/-- Computability here decides both membership and nonmembership. -/
theorem setReducible_empty_iff (A : Set ℕ) :
    SetReducible A ∅ ↔ Computable (characteristic A) := by
  constructor
  · intro h
    have h' : TuringReducible (oracle A) (fun _ => Part.some 0) := by
      change TuringReducible (oracle A) (oracle ∅) at h
      rwa [oracle_empty] at h
    exact h'.partrec_of_const
  · intro h
    exact h.partrec.turingReducible

namespace ClassicalDegree

instance : OrderBot ClassicalDegree where
  bot := ofSet ∅
  bot_le d := Quotient.inductionOn d fun A => by
    change SetReducible ∅ A
    rw [setReducible_iff_computableIn]
    rw [show characteristic ∅ = (fun _ : ℕ => (0 : ℕ)) from funext characteristic_empty]
    exact
      (ComputableIn.const 0 : ComputableIn {oracle A} (fun _ : ℕ => (0 : ℕ)))

@[simp] theorem ofSet_empty : ofSet ∅ = (⊥ : ClassicalDegree) := rfl

@[simp] theorem ofSet_eq_bot_iff (A : Set ℕ) :
    ofSet A = ⊥ ↔ Computable (characteristic A) := by
  rw [eq_bot_iff]
  exact setReducible_empty_iff A

end ClassicalDegree
end TuringJump
