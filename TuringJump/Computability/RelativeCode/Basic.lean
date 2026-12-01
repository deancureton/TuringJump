module

public import Mathlib.Computability.RecursiveIn
public import Mathlib.Computability.PartrecCode

/-! # Programs with one oracle

Finite syntax and natural-number indices for the singleton-oracle recursive calculus.
No universality or effectiveness theorem for the evaluator is assumed here.
-/

@[expose] public section

namespace TuringJump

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

/-- Every program denotes a function recursive in its oracle. -/
theorem eval_recursiveIn (g : ℕ →. ℕ) (c : RelativeCode) :
    Nat.RecursiveIn {g} (eval g c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle g (Set.mem_singleton g)
  | pair c d hc hd => exact .pair hc hd
  | comp c d hc hd => exact .comp hc hd
  | prec c d hc hd => exact .prec hc hd
  | rfind c hc => exact .rfind hc

/-- Completeness for precisely Mathlib's inductive oracle calculus. -/
theorem exists_code {g f : ℕ →. ℕ} (h : Nat.RecursiveIn {g} f) :
    ∃ c : RelativeCode, eval g c = f := by
  induction h with
  | zero => exact ⟨zero, rfl⟩
  | succ => exact ⟨succ, rfl⟩
  | left => exact ⟨left, rfl⟩
  | right => exact ⟨right, rfl⟩
  | oracle f hf => exact ⟨oracle, (Set.mem_singleton_iff.mp hf).symm⟩
  | pair _ _ hc hd =>
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨d, rfl⟩ := hd
      exact ⟨pair c d, rfl⟩
  | comp _ _ hc hd =>
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨d, rfl⟩ := hd
      exact ⟨comp c d, rfl⟩
  | prec _ _ hc hd =>
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨d, rfl⟩ := hd
      exact ⟨prec c d, rfl⟩
  | rfind _ hc =>
      obtain ⟨c, rfl⟩ := hc
      exact ⟨rfind c, rfl⟩

theorem recursiveIn_iff_exists_code (g f : ℕ →. ℕ) :
    Nat.RecursiveIn {g} f ↔ ∃ c : RelativeCode, eval g c = f :=
  ⟨exists_code, fun ⟨c, h⟩ => h ▸ eval_recursiveIn g c⟩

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

@[simp] theorem ofNat_encode (c : RelativeCode) : ofNat (Encodable.encode c) = c := by
  simp [ofNat, Encodable.encodek]

/-- The indexed partial functions used for a diagonal halting set. -/
def evalNat (g : ℕ →. ℕ) (e : ℕ) : ℕ →. ℕ := eval g (ofNat e)

theorem evalNat_recursiveIn (g : ℕ →. ℕ) (e : ℕ) :
    Nat.RecursiveIn {g} (evalNat g e) := eval_recursiveIn g _

theorem recursiveIn_iff_exists_index (g f : ℕ →. ℕ) :
    Nat.RecursiveIn {g} f ↔ ∃ e : ℕ, evalNat g e = f := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := exists_code h
    exact ⟨Encodable.encode c, by simp [evalNat]⟩
  · rintro ⟨e, rfl⟩
    exact evalNat_recursiveIn g e

/-- The same characterization for the polymorphic Mathlib interface. -/
theorem recursiveIn_iff_exists_eval (g f : ℕ →. ℕ) :
    RecursiveIn {g} f ↔ ∃ c : RelativeCode, eval g c = f := by
  rw [RecursiveIn.iff_nat, recursiveIn_iff_exists_code]

/-- The polymorphic interface also has a natural-number enumeration. -/
theorem recursiveIn_iff_exists_evalNat (g f : ℕ →. ℕ) :
    RecursiveIn {g} f ↔ ∃ e : ℕ, evalNat g e = f := by
  rw [RecursiveIn.iff_nat, recursiveIn_iff_exists_index]

end RelativeCode
end TuringJump
