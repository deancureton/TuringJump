module

public import TuringJump.Models.Cohen.FormulaSyntax

/-! An injective natural-number encoding of the finite membership syntax. -/

public section
namespace TuringJump.Models.CodedCohen

/-- Constructor-tagged natural number code of an actual indexed formula. -/
def Formula.code : {n : Nat} → Formula n → Nat
  | _, .mem i j => Nat.pair 0 (Nat.pair i.val j.val)
  | _, .eq i j => Nat.pair 1 (Nat.pair i.val j.val)
  | _, .falsum => Nat.pair 2 0
  | _, .and φ ψ => Nat.pair 3 (Nat.pair φ.code ψ.code)
  | _, .neg φ => Nat.pair 4 φ.code
  | _, .all φ => Nat.pair 5 φ.code

/-- The code retains every constructor, variable index, and subformula. -/
theorem Formula.code_injective (n : Nat) :
    Function.Injective (@Formula.code n) := by
  intro φ
  induction φ with
  | mem i j => intro ψ h; cases ψ <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | eq i j => intro ψ h; cases ψ <;> simp_all [Formula.code, Nat.pair_eq_pair, Fin.ext_iff]
  | falsum => intro ψ h; cases ψ <;> simp_all [Formula.code, Nat.pair_eq_pair]
  | and φ ψ ihφ ihψ =>
      intro χ h
      cases χ <;> simp [Formula.code, Nat.pair_eq_pair] at h
      exact congrArg₂ Formula.and (ihφ h.1) (ihψ h.2)
  | neg φ ih =>
      intro ψ h
      cases ψ <;> simp [Formula.code, Nat.pair_eq_pair] at h
      exact congrArg Formula.neg (ih h)
  | all φ ih =>
      intro ψ h
      cases ψ <;> simp [Formula.code, Nat.pair_eq_pair] at h
      exact congrArg Formula.all (ih h)

instance countableFormula (n : Nat) : Countable (Formula n) :=
  (Formula.code_injective n).countable

instance countableSigmaFormula : Countable (Sigma Formula) := inferInstance


end TuringJump.Models.CodedCohen
