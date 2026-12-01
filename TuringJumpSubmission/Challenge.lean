module

public import Mathlib.Computability.TuringDegree
public import Mathlib.Computability.PartrecCode
public import Mathlib.ModelTheory.Order

/-!
# Shore–Slaman jump definability: independent statement

The domain is the quotient of sets of natural numbers under mutual Turing reducibility,
using total characteristic oracles in Mathlib's inductive relative-recursion calculus.
The jump is the diagonal halting set of the explicitly numbered oracle programs below.
The theorem asserts that one parameter-free formula using only order and equality defines
this jump on every classical set degree. No operational oracle-machine equivalence is claimed.

The definitions come from the main development. The Solution proves both theorems stated here:
the jump preserves Turing reducibility, so it descends to degrees, and its graph on degrees
is definable without parameters.
-/

@[expose] public section

namespace TuringJump

/-- The characteristic function of a classical set, with membership coded by one. -/
noncomputable def characteristic (A : Set ℕ) (n : ℕ) : ℕ :=
  by classical exact if n ∈ A then 1 else 0

/-- A set oracle always answers, including negative membership queries. -/
noncomputable def oracle (A : Set ℕ) : ℕ →. ℕ :=
  fun n => Part.some (characteristic A n)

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

end ClassicalDegree

/-- Finite programs for a single partial-function oracle. -/
inductive RelativeCode where
  | zero | succ | left | right | oracle
  | pair : RelativeCode → RelativeCode → RelativeCode
  | comp : RelativeCode → RelativeCode → RelativeCode
  | prec : RelativeCode → RelativeCode → RelativeCode
  | rfind : RelativeCode → RelativeCode

namespace RelativeCode

/-- Interpretation with a supplied oracle, including genuinely partial oracles. -/
def eval (g : ℕ →. ℕ) : RelativeCode → ℕ →. ℕ
  | zero => fun _ => 0
  | succ => Nat.succ
  | left => fun n => n.unpair.1
  | right => fun n => n.unpair.2
  | oracle => g
  | pair c d => fun n => Nat.pair <$> eval g c n <*> eval g d n
  | comp c d => fun n => eval g d n >>= eval g c
  | prec c d => fun p =>
      let (a, n) := Nat.unpair p
      n.rec (eval g c a) fun y ih => do
        let i ← ih
        eval g d (Nat.pair a (Nat.pair y i))
  | rfind c => fun a => Nat.rfind fun n => (fun m => m = 0) <$> eval g c (Nat.pair a n)

/-- A structural encoding into Mathlib's already numbered finite programs.
The oracle and minimization use distinct tags. This is a syntax encoding only. -/
def toCode : RelativeCode → Nat.Partrec.Code
  | zero => .zero
  | succ => .succ
  | left => .left
  | right => .right
  | oracle => .rfind' .zero
  | pair c d => .pair (toCode c) (toCode d)
  | comp c d => .comp (toCode c) (toCode d)
  | prec c d => .prec (toCode c) (toCode d)
  | rfind c => .rfind' (.comp .zero (toCode c))

/-- Total syntax decoder; malformed tags default to zero. -/
def fromCode : Nat.Partrec.Code → RelativeCode
  | .zero => zero
  | .succ => succ
  | .left => left
  | .right => right
  | .pair c d => pair (fromCode c) (fromCode d)
  | .comp c d => comp (fromCode c) (fromCode d)
  | .prec c d => prec (fromCode c) (fromCode d)
  | .rfind' (.comp .zero c) => rfind (fromCode c)
  | .rfind' .zero => oracle
  | .rfind' _ => zero

@[simp] theorem fromCode_toCode (c : RelativeCode) : fromCode (toCode c) = c := by
  induction c <;> simp_all [toCode, fromCode]

instance : Encodable RelativeCode :=
  Encodable.ofLeftInverse toCode fromCode fromCode_toCode

/-- Enumeration by all natural numbers, using zero on invalid encodings. -/
def ofNat (n : ℕ) : RelativeCode := (Encodable.decode n).getD zero

/-- The indexed partial functions used for a diagonal halting set. -/
def evalNat (g : ℕ →. ℕ) (e : ℕ) : ℕ →. ℕ := eval g (ofNat e)

end RelativeCode

/-- Diagonal halting relative to a classical set oracle. -/
def setJump (A : Set ℕ) : Set ℕ :=
  {e | (RelativeCode.evalNat (oracle A) e e).Dom}

/-- The jump respects reducibility, so it descends to equivalence classes. -/
theorem SetReducible.jump {A B : Set ℕ} (h : SetReducible A B) :
    SetReducible (setJump A) (setJump B) := by
  sorry

namespace ClassicalDegree

/-- The jump descends to classical degrees by the actual index translation. -/
def jump : ClassicalDegree → ClassicalDegree :=
  Quotient.map setJump (fun _ _ h => ⟨h.1.jump, h.2.jump⟩)

open FirstOrder FirstOrder.Language

instance : Language.order.Structure ClassicalDegree := Language.orderStructure _

/-- A parameter-free first-order definition of the Turing jump, quantified over all
classical set degrees in the pure order structure. -/
theorem shore_slaman_jump_definable :
    ∃ phi : Language.order.Formula (Fin 2),
      ∀ v : Fin 2 → ClassicalDegree, phi.Realize v ↔ v 1 = jump (v 0) := by
  sorry

end ClassicalDegree
end TuringJump
