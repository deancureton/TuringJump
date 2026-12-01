module

public import TuringJump.Coding.OracleArithmetic.GraphSyntax

/-! # Literal first-order arithmetic with two unary set predicates

The only arithmetic function symbols are zero, successor, addition and
multiplication. Pairing and projections below are formulas, not new symbols.
The pairing formula uses exactly Mathlib's square pairing convention.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic.Standard

inductive Term (α : Type) where
  | var : α → Term α
  | zero : Term α
  | succ : Term α → Term α
  | add : Term α → Term α → Term α
  | mul : Term α → Term α → Term α

namespace Term

def eval (v : α → ℕ) : Term α → ℕ
  | .var a => v a
  | .zero => 0
  | .succ t => Nat.succ (eval v t)
  | .add t u => eval v t + eval v u
  | .mul t u => eval v t * eval v u

def rename (r : α → β) : Term α → Term β
  | .var a => .var (r a)
  | .zero => .zero
  | .succ t => .succ (rename r t)
  | .add t u => .add (rename r t) (rename r u)
  | .mul t u => .mul (rename r t) (rename r u)

@[simp] theorem eval_rename (r : α → β) (v : β → ℕ) (t : Term α) :
    (rename r t).eval v = t.eval (v ∘ r) := by
  induction t <;> simp_all [rename, eval]

def numeral : ℕ → Term α
  | 0 => .zero
  | n + 1 => .succ (numeral n)

@[simp] theorem eval_numeral (n : ℕ) (v : α → ℕ) : (numeral n).eval v = n := by
  induction n <;> simp_all [numeral, eval]

end Term

/-- Exactly equality, membership in S or B, and first-order logical syntax. -/
inductive Formula : Type → Type 1 where
  | equal {α : Type} : Term α → Term α → Formula α
  | setS {α : Type} : Term α → Formula α
  | setB {α : Type} : Term α → Formula α
  | falsum {α : Type} : Formula α
  | imp {α : Type} : Formula α → Formula α → Formula α
  | all {α : Type} : Formula (Option α) → Formula α

namespace Formula

def extend (n : ℕ) (v : α → ℕ) : Option α → ℕ := fun a => a.elim n v

def eval (S B : Set ℕ) (v : α → ℕ) : Formula α → Prop
  | .equal t u => t.eval v = u.eval v
  | .setS t => t.eval v ∈ S
  | .setB t => t.eval v ∈ B
  | .falsum => False
  | .imp φ ψ => eval S B v φ → eval S B v ψ
  | .all φ => ∀ n : ℕ, eval S B (extend n v) φ


def neg (φ : Formula α) : Formula α := .imp φ .falsum
def conj (φ ψ : Formula α) : Formula α := neg (.imp φ (neg ψ))
def disj (φ ψ : Formula α) : Formula α := .imp (neg φ) ψ
def ex (φ : Formula (Option α)) : Formula α := neg (.all (neg φ))

@[simp] theorem eval_neg (φ : Formula α) :
    (neg φ).eval S B v ↔ ¬ φ.eval S B v := Iff.rfl
@[simp] theorem eval_conj (φ ψ : Formula α) :
    (conj φ ψ).eval S B v ↔ φ.eval S B v ∧ ψ.eval S B v := by
  classical
  simp [conj, neg, eval]
@[simp] theorem eval_disj (φ ψ : Formula α) :
    (disj φ ψ).eval S B v ↔ φ.eval S B v ∨ ψ.eval S B v := by
  classical
  by_cases h : φ.eval S B v <;> simp [disj, neg, eval, h]
@[simp] theorem eval_ex (φ : Formula (Option α)) :
    (ex φ).eval S B v ↔ ∃ n : ℕ, φ.eval S B (extend n v) := by
  classical
  simp [ex, neg, eval]

end Formula

/-- Strict comparison, expressed using an additive difference witness. -/
def lessFormula (t u : Term α) : Formula α :=
  Formula.ex (.equal (.add (t.rename some) (.succ (.var none))) (u.rename some))

@[simp] theorem eval_lessFormula (t u : Term α) (S B : Set ℕ) (v : α → ℕ) :
    (lessFormula t u).eval S B v ↔ t.eval v < u.eval v := by
  simp only [lessFormula, Formula.eval_ex, Formula.eval, Term.eval, Term.eval_rename]
  change (∃ n, t.eval v + (n + 1) = u.eval v) ↔ t.eval v < u.eval v
  constructor
  · rintro ⟨n, hn⟩; omega
  · intro h
    exact ⟨u.eval v - t.eval v - 1, by omega⟩

/-- The actual square/max pairing graph; no pairing symbol is added to Term. -/
def pairFormula (t u out : Term α) : Formula α :=
  Formula.disj
    (Formula.conj (lessFormula t u) (.equal (.add (.mul u u) t) out))
    (Formula.conj (Formula.neg (lessFormula t u))
      (.equal (.add (.add (.mul t t) t) u) out))

@[simp] theorem eval_pairFormula (t u out : Term α) (S B : Set ℕ) (v : α → ℕ) :
    (pairFormula t u out).eval S B v ↔ Nat.pair (t.eval v) (u.eval v) = out.eval v := by
  simp only [pairFormula, Formula.eval_disj, Formula.eval_conj, eval_lessFormula,
    Formula.eval_neg, Formula.eval, Term.eval]
  by_cases h : t.eval v < u.eval v <;> simp [Nat.pair, h]

/-- First projection is the unique first coordinate in the arithmetic pair graph. -/
def leftFormula (t out : Term α) : Formula α :=
  Formula.ex (pairFormula (out.rename some) (.var none) (t.rename some))

/-- Second projection is the unique second coordinate in the arithmetic pair graph. -/
def rightFormula (t out : Term α) : Formula α :=
  Formula.ex (pairFormula (.var none) (out.rename some) (t.rename some))

@[simp] theorem eval_leftFormula (t out : Term α) (S B : Set ℕ) (v : α → ℕ) :
    (leftFormula t out).eval S B v ↔ (t.eval v).unpair.1 = out.eval v := by
  simp only [leftFormula, Formula.eval_ex, eval_pairFormula, Term.eval_rename, Term.eval]
  change (∃ n, Nat.pair (out.eval v) n = t.eval v) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    rw [← hn, Nat.unpair_pair]
  · intro h
    exact ⟨(t.eval v).unpair.2, by rw [← h, Nat.pair_unpair]⟩

@[simp] theorem eval_rightFormula (t out : Term α) (S B : Set ℕ) (v : α → ℕ) :
    (rightFormula t out).eval S B v ↔ (t.eval v).unpair.2 = out.eval v := by
  simp only [rightFormula, Formula.eval_ex, eval_pairFormula, Term.eval_rename, Term.eval]
  change (∃ n, Nat.pair n (out.eval v) = t.eval v) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    rw [← hn, Nat.unpair_pair]
  · intro h
    exact ⟨(t.eval v).unpair.1, by rw [← h, Nat.pair_unpair]⟩

/-- An oracle output is a numeric bit, constrained by the second set predicate. -/
def oracleFormula (t out : Term α) : Formula α :=
  Formula.disj
    (Formula.conj (.setB t) (.equal (.succ .zero) out))
    (Formula.conj (Formula.neg (.setB t)) (.equal .zero out))

@[simp] theorem eval_oracleFormula (t out : Term α) (S B : Set ℕ) (v : α → ℕ) :
    (oracleFormula t out).eval S B v ↔ characteristic B (t.eval v) = out.eval v := by
  classical
  by_cases h : t.eval v ∈ B <;> simp [oracleFormula, Formula.eval, Term.eval,
    characteristic, h]

/-- Membership uses two arithmetic pair witnesses, including the literal column. -/
def graphFormula (s : ℕ) (t u : Term α) : Formula α :=
  Formula.ex (Formula.ex (Formula.conj
    (pairFormula (t.rename (some ∘ some)) (u.rename (some ∘ some))
      (.var (some none)))
    (Formula.conj (pairFormula (Term.numeral s) (.var (some none)) (.var none))
      (.setS (.var none)))))

@[simp] theorem eval_graphFormula (s : ℕ) (t u : Term α)
    (S B : Set ℕ) (v : α → ℕ) :
    (graphFormula s t u).eval S B v ↔ Nat.pair s (Nat.pair (t.eval v) (u.eval v)) ∈ S := by
  simp [graphFormula, Formula.eval, Term.eval, Formula.extend, Function.comp_def]

end TuringJump.Coding.OracleArithmetic.Standard
