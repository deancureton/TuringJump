module

public import TuringJump.Computability.Oracle.Basic

/-!
# Classical set degrees

The ambient domain is the quotient of sets of naturals, not the quotient of all
partial functions. The map to Mathlib's degrees is an order embedding with image
exactly the degrees admitting a characteristic-oracle representative.
-/

@[expose] public section

namespace TuringJump

/-- The equivalence relation on classical set oracles. -/
def setDegreeSetoid : Setoid (Set ℕ) := AntisymmRel.setoid _ SetReducible

/-- Classical degrees in the inductive oracle-recursion model. -/
def ClassicalDegree := Quotient setDegreeSetoid

namespace ClassicalDegree

/-- The degree of a classical set. -/
def ofSet (A : Set ℕ) : ClassicalDegree := Quotient.mk _ A

@[simp] theorem ofSet_eq_iff (A B : Set ℕ) :
    ofSet A = ofSet B ↔ SetEquivalent A B := Quotient.eq

instance : LE ClassicalDegree where
  le a b := Quotient.liftOn₂ a b SetReducible fun _ _ _ _ hA hB =>
    propext ⟨fun h => hA.2.trans (h.trans hB.1),
      fun h => hA.1.trans (h.trans hB.2)⟩

@[simp] theorem ofSet_le_iff (A B : Set ℕ) :
    ofSet A ≤ ofSet B ↔ SetReducible A B := Iff.rfl

instance : PartialOrder ClassicalDegree where
  le_refl a := Quotient.inductionOn a SetReducible.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => SetReducible.trans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ hab hba => Quotient.sound ⟨hab, hba⟩

/-- Forget that the representative is a classical set oracle. -/
noncomputable def toTuringDegree : ClassicalDegree → TuringDegree :=
  Quotient.lift (fun A => toAntisymmetrization TuringReducible (oracle A))
    (fun _ _ h => Quotient.sound h)


@[simp] theorem toTuringDegree_le_iff (a b : ClassicalDegree) :
    toTuringDegree a ≤ toTuringDegree b ↔ a ≤ b :=
  Quotient.inductionOn₂ a b fun _ _ => Iff.rfl

/-- A faithful order inclusion, without asserting that all partial-function
oracles represent classical degrees. -/
noncomputable def orderEmbedding : ClassicalDegree ↪o TuringDegree where
  toFun := toTuringDegree
  inj' a b h := le_antisymm
    ((toTuringDegree_le_iff a b).mp (le_of_eq h))
    ((toTuringDegree_le_iff b a).mp (le_of_eq h.symm))
  map_rel_iff' := toTuringDegree_le_iff _ _


end ClassicalDegree
end TuringJump
