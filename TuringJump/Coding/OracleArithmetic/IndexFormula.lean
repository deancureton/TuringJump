module

public import TuringJump.Coding.OracleArithmetic.Elimination
public import TuringJump.Coding.Primitive.IndexGuards

/-! Actual finite oracle-arithmetic formulas for guarded index totality,
reducibility and degree equality. Every quantifier is a natural-number binder. -/

@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

abbrev ProgramTerm (α : Type) := Term PrimitiveCode α
abbrev ProgramFormula (α : Type) := Formula PrimitiveCode α

def one : Term σ α := .succ .zero

/-- The displayed universal/existential variables are input and finite fuel. -/
noncomputable def totalIndexFormula (e : ProgramTerm α) : ProgramFormula α :=
  .all (Formula.ex (.equal
    (.program PrimitiveCode.totalBinaryCheckCode
      (.pair ((e.rename some).rename some) (.pair (.var (some none)) (.var none)))) one))

/-- The three binders are reduction index, input, and the paired finite fuels. -/
noncomputable def reducibleIndexFormula (e f : ProgramTerm α) : ProgramFormula α :=
  Formula.ex (.all (Formula.ex (.equal
    (.program PrimitiveCode.orderCheckCode
      (.pair (((e.rename some).rename some).rename some)
        (.pair (((f.rename some).rename some).rename some)
          (.pair (.var (some (some none))) (.pair (.var (some none)) (.var none)))))) one)))

noncomputable def equivalentIndexFormula (e f : ProgramTerm α) : ProgramFormula α :=
  Formula.conj (reducibleIndexFormula e f) (reducibleIndexFormula f e)

theorem eval_totalIndexFormula (B : Set ℕ) (v : α → ℕ) (e : ProgramTerm α) :
    (totalIndexFormula e).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      TotalBinary B (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) := by
  simp only [totalIndexFormula,Formula.eval,Formula.eval_ex,Term.eval,one,Term.eval_rename]
  simpa only [Function.comp_def,Formula.extend,Option.elim_some,Option.elim_none] using
    (PrimitiveCode.totalBinary_iff_primitiveCode B
      (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)).symm

theorem eval_reducibleIndexFormula (B : Set ℕ) (v : α → ℕ) (e f : ProgramTerm α)
    (he : TotalBinary B (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
    (hf : TotalBinary B (f.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) :
    (reducibleIndexFormula e f).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      SetReducible (indexedSet B (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (indexedSet B (f.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) := by
  simp only [reducibleIndexFormula,Formula.eval_ex,Formula.eval,Term.eval,one,Term.eval_rename]
  simpa only [Function.comp_def,Formula.extend,Option.elim_some,Option.elim_none] using
    (PrimitiveCode.indexedSet_reducible_iff_primitiveCode B _ _ he hf).symm

theorem eval_equivalentIndexFormula (B : Set ℕ) (v : α → ℕ) (e f : ProgramTerm α)
    (he : TotalBinary B (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
    (hf : TotalBinary B (f.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) :
    (equivalentIndexFormula e f).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      SetEquivalent (indexedSet B (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v))
        (indexedSet B (f.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)) := by
  rw [equivalentIndexFormula,Formula.eval_conj,eval_reducibleIndexFormula B v e f he hf,
    eval_reducibleIndexFormula B v f e hf he]

end TuringJump.Coding.OracleArithmetic
