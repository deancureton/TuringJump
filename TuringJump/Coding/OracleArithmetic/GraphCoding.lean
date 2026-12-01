module

public import TuringJump.Coding.OracleArithmetic.GraphSyntax
public import TuringJump.Coding.OracleArithmetic.Elimination

/-! # Literal elimination of finite auxiliary functions into one graph real

All intermediate values are bound natural variables. No semantic evaluator atom
or function quantifier occurs in the compiled formula.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic.Graph

/-- The graph of a source term, with capture-avoiding renaming of its inputs. -/
def compileTerm (t : OracleArithmetic.Term (Fin N) α) (r : α → β)
    (out : Term β) : Formula N β :=
  match t with
  | .var a => .equal (.var (r a)) out
  | .zero => .equal .zero out
  | .succ t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.equal (.succ (.var none)) (out.rename some)))
  | .pair t u => Formula.ex (Formula.ex (Formula.conj
      (compileTerm t (some ∘ some ∘ r) (.var (some none)))
      (Formula.conj (compileTerm u (some ∘ some ∘ r) (.var none))
        (.equal (.pair (.var (some none)) (.var none)) (out.rename (some ∘ some))))))
  | .left t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.equal (.left (.var none)) (out.rename some)))
  | .right t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.equal (.right (.var none)) (out.rename some)))
  | .oracle t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.equal (.oracle (.var none)) (out.rename some)))
  | .program s t => Formula.ex (Formula.conj
      (compileTerm t (some ∘ r) (.var none))
      (.graph s (.var none) (out.rename some)))

@[simp] theorem eval_compileTerm (t : OracleArithmetic.Term (Fin N) α)
    (r : α → β) (out : Term β) (S : Set ℕ) (p : Fin N → ℕ → ℕ)
    (g : ℕ → ℕ) (v : β → ℕ) (h : actualGraphRealizes S p) :
    (compileTerm t r out).eval S g v ↔ t.eval p g (v ∘ r) = out.eval g v := by
  induction t generalizing β with
  | var a => rfl
  | zero => rfl
  | succ t ih | left t ih | right t ih | oracle t ih =>
    simp [compileTerm, Formula.eval, ih, Term.eval, OracleArithmetic.Term.eval,
      Formula.extend, Function.comp_def]
  | pair t u ht hu =>
    simp [compileTerm, Formula.eval, ht, hu, Term.eval, OracleArithmetic.Term.eval,
      Formula.extend, Function.comp_def]
  | program s t ih =>
    simp [compileTerm, Formula.eval, ih, Term.eval, OracleArithmetic.Term.eval,
      (show ∀ s n v, realGraph S s n v ↔ p s n = v from h), Formula.extend, Function.comp_def]

/-- Literal compilation, preserving free variables and every original Nat binder. -/
def compile : OracleArithmetic.Formula (Fin N) α → Formula N α
  | .equal t u => Formula.ex (Formula.conj
      (compileTerm t some (.var none)) (compileTerm u some (.var none)))
  | .falsum => .falsum
  | .imp φ ψ => .imp (compile φ) (compile ψ)
  | .all φ => .all (compile φ)

@[simp] theorem eval_compile (ψ : OracleArithmetic.Formula (Fin N) α)
    (S : Set ℕ) (p : Fin N → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ)
    (h : actualGraphRealizes S p) :
    (compile ψ).eval S g v ↔ ψ.eval p g v := by
  induction ψ with
  | equal t u =>
    simp only [compile, Formula.eval_ex, Formula.eval_conj]
    simp_rw [eval_compileTerm _ _ _ _ p _ _ h]
    simp [Formula.extend, Term.eval, Function.comp_def, OracleArithmetic.Formula.eval, eq_comm]
  | falsum => rfl
  | imp φ ψ hφ hψ => exact imp_congr (hφ v) (hψ v)
  | all φ ih => exact forall_congr' (fun n => ih (Formula.extend n v))

/-- Total and single valued for one named graph column; the only binders are Nat. -/
def graphColumnTotalFormula (s : Fin N) : Formula N α :=
  .all (Formula.ex (Formula.conj
    (.graph s (.var (some none)) (.var none))
    (.all (.imp (.graph s (.var (some (some none))) (.var none))
      (.equal (.var none) (.var (some none)))))))

@[simp] theorem eval_graphColumnTotalFormula (s : Fin N)
    (S : Set ℕ) (g : ℕ → ℕ) (v : α → ℕ) :
    (graphColumnTotalFormula s).eval S g v ↔ ∀ n, ∃! w, realGraph S s n w := by
  simp [graphColumnTotalFormula, Formula.eval, Term.eval, Formula.extend, ExistsUnique]

def Formula.conjoin : List (Formula N α) → Formula N α
  | [] => .imp .falsum .falsum
  | φ :: rest => Formula.conj φ (Formula.conjoin rest)

theorem Formula.eval_conjoin (l : List (Formula N α)) :
    (Formula.conjoin l).eval S g v ↔ ∀ φ ∈ l, φ.eval S g v := by
  induction l with
  | nil => simp [Formula.conjoin, Formula.eval]
  | cons φ rest ih => simp [Formula.conjoin, ih]

/-- A finite conjunction of literal first-order Nat formulas, including N=0. -/
def literalGraphTotalFormula (N : ℕ) : Formula N α :=
  Formula.conjoin ((List.finRange N).map graphColumnTotalFormula)

@[simp] theorem eval_literalGraphTotalFormula (N : ℕ)
    (S : Set ℕ) (g : ℕ → ℕ) (v : α → ℕ) :
    (literalGraphTotalFormula N).eval S g v ↔ TotalFunctionGraphN N S := by
  simp [literalGraphTotalFormula, Formula.eval_conjoin, TotalFunctionGraphN]

/-- Exactly one universal real replaces the entire finite family of functions. -/
theorem forall_aux_iff_forall_graph (ψ : OracleArithmetic.Formula (Fin N) α)
    (g : ℕ → ℕ) (v : α → ℕ) :
    (∀ p : Fin N → ℕ → ℕ, ψ.eval p g v) ↔
      ∀ S : Set ℕ, TotalFunctionGraphN N S → (compile ψ).eval S g v := by
  constructor
  · intro h S hS
    exact (eval_compile ψ S (decodeGraph S hS) g v (decodeGraph_realizes S hS)).2
      (h (decodeGraph S hS))
  · intro h p
    exact (eval_compile ψ (canonicalGraph p) p g v (canonicalGraph_realizes p)).1
      (h (canonicalGraph p) (canonicalGraph_total p))

/-- The totality guard is itself a literal first-order AST. -/
def graphMatrix (ψ : OracleArithmetic.Formula (Fin N) α) : Formula N α :=
  .imp (literalGraphTotalFormula N) (compile ψ)

theorem forall_aux_iff_forall_graphMatrix (ψ : OracleArithmetic.Formula (Fin N) α)
    (g : ℕ → ℕ) (v : α → ℕ) :
    (∀ p : Fin N → ℕ → ℕ, ψ.eval p g v) ↔
      ∀ S : Set ℕ, (graphMatrix ψ).eval S g v := by
  simpa [graphMatrix, Formula.eval] using forall_aux_iff_forall_graph ψ g v

/-- Reindex any finite alphabet; no chosen enumeration is an extra hypothesis. -/
noncomputable def finPrograms [Fintype σ] (ψ : OracleArithmetic.Formula σ α) :
    OracleArithmetic.Formula (Fin (Fintype.card σ)) α :=
  ψ.bindPrograms (fun s => .program (Fintype.equivFin σ s) (.var ()))

@[simp] theorem eval_finPrograms [Fintype σ] (ψ : OracleArithmetic.Formula σ α)
    (p : Fin (Fintype.card σ) → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ) :
    (finPrograms ψ).eval p g v ↔ ψ.eval (fun s => p (Fintype.equivFin σ s)) g v := by
  simp [finPrograms, OracleArithmetic.Term.eval]

noncomputable def finiteGraphMatrix [Fintype σ] (ψ : OracleArithmetic.Formula σ α) :
    Formula (Fintype.card σ) α := graphMatrix (finPrograms ψ)

theorem forall_finite_aux_iff_forall_graphMatrix [Fintype σ]
    (ψ : OracleArithmetic.Formula σ α) (g : ℕ → ℕ) (v : α → ℕ) :
    (∀ p : σ → ℕ → ℕ, ψ.eval p g v) ↔
      ∀ S : Set ℕ, (finiteGraphMatrix ψ).eval S g v := by
  rw [finiteGraphMatrix, ← forall_aux_iff_forall_graphMatrix]
  constructor
  · intro h p
    exact (eval_finPrograms ψ p g v).2 (h _)
  · intro h p
    have hp := (eval_finPrograms ψ (fun i => p ((Fintype.equivFin σ).symm i)) g v).1
      (h (fun i => p ((Fintype.equivFin σ).symm i)))
    simpa using hp

/-- Apply graph compilation directly to the actual finite primitive clauses. -/
noncomputable def primitiveGraphMatrix [Fintype σ] (c : σ → PrimitiveCode)
    (ψ : OracleArithmetic.Formula σ α) : Formula (Fintype.card (AuxSlots c)) α :=
  finiteGraphMatrix (eliminationMatrix c ψ)

theorem eval_iff_forall_primitiveGraphMatrix [Fintype σ] (c : σ → PrimitiveCode)
    (ψ : OracleArithmetic.Formula σ α) (g : ℕ → ℕ) (v : α → ℕ) :
    ψ.eval (fun s => PrimitiveCode.eval g (c s)) g v ↔
      ∀ S : Set ℕ, (primitiveGraphMatrix c ψ).eval S g v := by
  rw [primitiveGraphMatrix, ← forall_finite_aux_iff_forall_graphMatrix]
  exact eval_iff_forall_matrix c ψ g v

/-- Automatic finite support extraction followed by both literal compilations. -/
noncomputable def primitiveFormulaGraphMatrix (ψ : OracleArithmetic.Formula PrimitiveCode α) :
    Formula (Fintype.card (AuxSlots (supportedCode ψ))) α :=
  primitiveGraphMatrix (supportedCode ψ) (restrictPrograms ψ)

theorem eval_iff_forall_primitiveFormulaGraphMatrix
    (ψ : OracleArithmetic.Formula PrimitiveCode α) (g : ℕ → ℕ) (v : α → ℕ) :
    ψ.eval (fun c => PrimitiveCode.eval g c) g v ↔
      ∀ S : Set ℕ, (primitiveFormulaGraphMatrix ψ).eval S g v := by
  rw [primitiveFormulaGraphMatrix, ← eval_iff_forall_primitiveGraphMatrix]
  exact (eval_restrictPrograms ψ g v).symm

end TuringJump.Coding.OracleArithmetic.Graph
