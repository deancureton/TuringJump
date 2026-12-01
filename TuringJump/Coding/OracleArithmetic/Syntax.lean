module

public import TuringJump.Coding.Primitive.Clauses

/-! # Literal natural-number syntax with oracle and named unary programs

Every binder ranges over naturals. Program symbols are syntactic names, not
arbitrary predicate atoms. The elimination module replaces them by finite
function slots constrained by literal equations.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic

inductive Term (σ α : Type) where
  | var : α → Term σ α
  | zero : Term σ α
  | succ : Term σ α → Term σ α
  | pair : Term σ α → Term σ α → Term σ α
  | left : Term σ α → Term σ α
  | right : Term σ α → Term σ α
  | oracle : Term σ α → Term σ α
  | program : σ → Term σ α → Term σ α

namespace Term

def eval (p : σ → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ) : Term σ α → ℕ
  | .var a => v a
  | .zero => 0
  | .succ t => Nat.succ (eval p g v t)
  | .pair t u => Nat.pair (eval p g v t) (eval p g v u)
  | .left t => (eval p g v t).unpair.1
  | .right t => (eval p g v t).unpair.2
  | .oracle t => g (eval p g v t)
  | .program s t => p s (eval p g v t)

def subst (s : α → Term σ β) : Term σ α → Term σ β
  | .var a => s a
  | .zero => .zero
  | .succ t => .succ (subst s t)
  | .pair t u => .pair (subst s t) (subst s u)
  | .left t => .left (subst s t)
  | .right t => .right (subst s t)
  | .oracle t => .oracle (subst s t)
  | .program a t => .program a (subst s t)

def rename (r : α → β) : Term σ α → Term σ β := subst (.var ∘ r)

@[simp] theorem eval_subst (s : α → Term σ β) (p : σ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : β → ℕ) (t : Term σ α) :
    (subst s t).eval p g v = t.eval p g (fun a => (s a).eval p g v) := by
  induction t <;> simp_all [subst, eval]

@[simp] theorem eval_rename (r : α → β) (p : σ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : β → ℕ) (t : Term σ α) :
    (rename r t).eval p g v = t.eval p g (v ∘ r) := by
  simp [rename, eval, Function.comp_def]

def programs : Term σ α → List σ
  | .var _ | .zero => []
  | .succ t | .left t | .right t | .oracle t => programs t
  | .pair t u => programs t ++ programs u
  | .program s t => s :: programs t

theorem eval_congr_programs (t : Term σ α) (p q : σ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : α → ℕ) (h : ∀ s ∈ t.programs, p s = q s) :
    t.eval p g v = t.eval q g v := by
  induction t with
  | var a => rfl
  | zero => rfl
  | succ t ih | left t ih | right t ih | oracle t ih =>
    simp_all [programs, eval]
  | pair t u ht hu =>
    simp only [programs, List.mem_append, or_imp, forall_and] at h
    simp [eval, ht h.1, hu h.2]
  | program s t ih =>
    simp only [programs, List.mem_cons, forall_eq_or_imp] at h
    simp [eval, h.1, ih h.2]

end Term

inductive Formula (σ : Type) : Type → Type 1 where
  | equal {α : Type} : Term σ α → Term σ α → Formula σ α
  | falsum {α : Type} : Formula σ α
  | imp {α : Type} : Formula σ α → Formula σ α → Formula σ α
  | all {α : Type} : Formula σ (Option α) → Formula σ α

namespace Formula

def extend (n : ℕ) (v : α → ℕ) : Option α → ℕ := fun a => a.elim n v

def eval (p : σ → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ) : Formula σ α → Prop
  | .equal t u => t.eval p g v = u.eval p g v
  | .falsum => False
  | .imp φ ψ => eval p g v φ → eval p g v ψ
  | .all φ => ∀ n : ℕ, eval p g (extend n v) φ

def rename (r : α → β) : Formula σ α → Formula σ β
  | .equal t u => .equal (t.rename r) (u.rename r)
  | .falsum => .falsum
  | .imp φ ψ => .imp (rename r φ) (rename r ψ)
  | .all φ => .all (rename (Option.map r) φ)

@[simp] theorem eval_rename (r : α → β) (p : σ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : β → ℕ) (φ : Formula σ α) :
    (rename r φ).eval p g v ↔ φ.eval p g (v ∘ r) := by
  induction φ generalizing β with
  | equal t u => simp [rename, eval]
  | falsum => rfl
  | imp φ ψ hφ hψ => simp [rename, eval, hφ, hψ]
  | all φ ih =>
    simp only [rename, eval, ih]
    have h (n : ℕ) : extend n v ∘ Option.map r = extend n (v ∘ r) := by
      funext a; cases a <;> rfl
    simp only [h]


def neg (φ : Formula σ α) : Formula σ α := .imp φ .falsum
def conj (φ ψ : Formula σ α) : Formula σ α := neg (.imp φ (neg ψ))
def ex (φ : Formula σ (Option α)) : Formula σ α := neg (.all (neg φ))

@[simp] theorem eval_conj (φ ψ : Formula σ α) :
    (conj φ ψ).eval p g v ↔ φ.eval p g v ∧ ψ.eval p g v := by
  classical
  simp [conj, neg, eval]
@[simp] theorem eval_ex (φ : Formula σ (Option α)) :
    (ex φ).eval p g v ↔ ∃ n : ℕ, φ.eval p g (extend n v) := by
  classical
  simp [ex, neg, eval]

def programs : Formula σ α → List σ
  | .equal t u => t.programs ++ u.programs
  | .falsum => []
  | .imp φ ψ => programs φ ++ programs ψ
  | .all φ => programs φ

theorem eval_congr_programs (φ : Formula σ α) (p q : σ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : α → ℕ) (h : ∀ s ∈ φ.programs, p s = q s) :
    φ.eval p g v ↔ φ.eval q g v := by
  induction φ with
  | equal t u =>
    simp only [programs, List.mem_append, or_imp, forall_and] at h
    simp [eval, t.eval_congr_programs p q g v h.1,
      u.eval_congr_programs p q g v h.2]
  | falsum => rfl
  | imp φ ψ hφ hψ =>
    simp only [programs, List.mem_append, or_imp, forall_and] at h
    exact imp_congr (hφ v h.1) (hψ v h.2)
  | all φ ih =>
    exact forall_congr' (fun n => ih (extend n v) h)

end Formula
end TuringJump.Coding.OracleArithmetic
