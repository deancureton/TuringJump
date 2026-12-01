module

public import TuringJump.Coding.OracleStandard.Arithmetic
public import TuringJump.Coding.OracleArithmetic.GraphCoding

/-! # Compile graph formulas to ordinary arithmetic

Every introduced witness is a natural number. The output syntax contains only
zero, successor, addition, multiplication, equality, and the two unary predicates
S and B. In particular the compiler removes square pairing, both projections,
and characteristic-oracle application rather than adding symbols for them.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic.Standard

/-- Relational term translation; r names inputs and out is an arithmetic term. -/
def compileTerm (t : Graph.Term α) (r : α → β) (out : Term β) : Formula β :=
  match t with
  | .var a => .equal (.var (r a)) out
  | .zero => .equal .zero out
  | .succ t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.equal (.succ (.var none)) (out.rename some)))
  | .pair t u => Formula.ex (Formula.ex (Formula.conj
      (compileTerm t (some ∘ some ∘ r) (.var (some none)))
      (Formula.conj (compileTerm u (some ∘ some ∘ r) (.var none))
        (pairFormula (.var (some none)) (.var none) (out.rename (some ∘ some))))))
  | .left t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (leftFormula (.var none) (out.rename some)))
  | .right t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (rightFormula (.var none) (out.rename some)))
  | .oracle t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (oracleFormula (.var none) (out.rename some)))

@[simp] theorem eval_compileTerm (t : Graph.Term α) (r : α → β)
    (out : Term β) (S B : Set ℕ) (v : β → ℕ) :
    (compileTerm t r out).eval S B v ↔
      t.eval (characteristic B) (v ∘ r) = out.eval v := by
  induction t generalizing β with
  | var a => rfl
  | zero => rfl
  | succ t ih | left t ih | right t ih | oracle t ih =>
    simp [compileTerm, Formula.eval, ih, Term.eval, Graph.Term.eval,
      Formula.extend, Function.comp_def]
  | pair t u ht hu =>
    simp [compileTerm, ht, hu, Term.eval, Graph.Term.eval,
      Formula.extend, Function.comp_def]

/-- Structural compiler, preserving every original natural-number quantifier. -/
def compile : Graph.Formula N α → Formula α
  | .equal t u => Formula.ex (Formula.conj
      (compileTerm t some (.var none)) (compileTerm u some (.var none)))
  | .graph s t u => Formula.ex (Formula.ex (Formula.conj
      (compileTerm t (some ∘ some) (.var (some none)))
      (Formula.conj (compileTerm u (some ∘ some) (.var none))
        (graphFormula s.val (.var (some none)) (.var none)))))
  | .falsum => .falsum
  | .imp φ ψ => .imp (compile φ) (compile ψ)
  | .all φ => .all (compile φ)

/-- Exact for arbitrary S,B and valuations, with no total-graph assumption and N=0
included. The original oracle is exactly the characteristic function of B. -/
@[simp] theorem eval_compile (ψ : Graph.Formula N α)
    (S B : Set ℕ) (v : α → ℕ) :
    (compile ψ).eval S B v ↔ ψ.eval S (characteristic B) v := by
  induction ψ with
  | equal t u =>
    simp [compile, Term.eval, Formula.extend, Function.comp_def,
      Graph.Formula.eval, eq_comm]
  | graph s t u =>
    simp [compile, Term.eval, Formula.extend, Function.comp_def,
      Graph.Formula.eval, Graph.realGraph]
  | falsum => rfl
  | imp φ ψ hφ hψ => exact imp_congr (hφ v) (hψ v)
  | all φ ih => exact forall_congr' (fun n => ih (Formula.extend n v))


/-- Automatic finite support and literal arithmetic compilation for any original
primitive-program formula. No program or evaluator occurs in the output AST. -/
noncomputable def primitiveFormulaGraphMatrix
    (ψ : OracleArithmetic.Formula PrimitiveCode α) : Formula α :=
  compile (Graph.primitiveFormulaGraphMatrix ψ)

theorem eval_iff_forall_primitiveFormulaGraphMatrix
    (ψ : OracleArithmetic.Formula PrimitiveCode α) (B : Set ℕ) (v : α → ℕ) :
    ψ.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v ↔
      ∀ S : Set ℕ, (primitiveFormulaGraphMatrix ψ).eval S B v := by
  simp only [primitiveFormulaGraphMatrix, eval_compile]
  exact Graph.eval_iff_forall_primitiveFormulaGraphMatrix ψ (characteristic B) v

end TuringJump.Coding.OracleArithmetic.Standard
