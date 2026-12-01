module

public import TuringJump.Coding.OracleArithmetic.Syntax

/-! # One real coding a finite family of total unary functions

The graph language has no auxiliary function term. All its binders range over
naturals. Pairing, projections and the original oracle remain explicit operations;
ordinary arithmetic requires a translation of these explicit operations.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic.Graph

def realGraph (S : Set ℕ) (s : Fin N) (n v : ℕ) : Prop :=
  Nat.pair s.val (Nat.pair n v) ∈ S

def TotalFunctionGraphN (N : ℕ) (S : Set ℕ) : Prop :=
  ∀ s : Fin N, ∀ n : ℕ, ∃! v : ℕ, realGraph S s n v

def actualGraphRealizes (S : Set ℕ) (p : Fin N → ℕ → ℕ) : Prop :=
  ∀ s n v, realGraph S s n v ↔ p s n = v

/-- Constructed for every family, including the empty family. -/
def canonicalGraph (p : Fin N → ℕ → ℕ) : Set ℕ :=
  {k | ∃ s n, k = Nat.pair s.val (Nat.pair n (p s n))}

@[simp] theorem canonicalGraph_realizes (p : Fin N → ℕ → ℕ) :
    actualGraphRealizes (canonicalGraph p) p := by
  intro s n v
  simp only [realGraph, canonicalGraph, Set.mem_ofPred_eq, Nat.pair_eq_pair]
  constructor
  · rintro ⟨t, m, h, hn, hv⟩
    have ht : s = t := Fin.ext h
    subst t
    subst m
    exact hv.symm
  · intro h
    exact ⟨s, n, rfl, rfl, h.symm⟩

theorem actualGraphRealizes.total {p : Fin N → ℕ → ℕ} (h : actualGraphRealizes S p) :
    TotalFunctionGraphN N S := by
  intro s n
  exact ⟨p s n, (h s n _).2 rfl, fun v hv => ((h s n v).1 hv).symm⟩

theorem canonicalGraph_total (p : Fin N → ℕ → ℕ) :
    TotalFunctionGraphN N (canonicalGraph p) := (canonicalGraph_realizes p).total

noncomputable def decodeGraph (S : Set ℕ) (h : TotalFunctionGraphN N S) :
    Fin N → ℕ → ℕ := fun s n => Classical.choose (h s n).exists

theorem decodeGraph_realizes (S : Set ℕ) (h : TotalFunctionGraphN N S) :
    actualGraphRealizes S (decodeGraph S h) := by
  intro s n v
  have hd : realGraph S s n (decodeGraph S h s n) :=
    Classical.choose_spec (h s n).exists
  constructor
  · intro hv
    exact (h s n).unique hd hv
  · intro hv
    rw [← hv]
    exact hd

inductive Term (α : Type) where
  | var : α → Term α
  | zero : Term α
  | succ : Term α → Term α
  | pair : Term α → Term α → Term α
  | left : Term α → Term α
  | right : Term α → Term α
  | oracle : Term α → Term α

namespace Term

def eval (g : ℕ → ℕ) (v : α → ℕ) : Term α → ℕ
  | .var a => v a
  | .zero => 0
  | .succ t => Nat.succ (eval g v t)
  | .pair t u => Nat.pair (eval g v t) (eval g v u)
  | .left t => (eval g v t).unpair.1
  | .right t => (eval g v t).unpair.2
  | .oracle t => g (eval g v t)

def subst (s : α → Term β) : Term α → Term β
  | .var a => s a
  | .zero => .zero
  | .succ t => .succ (subst s t)
  | .pair t u => .pair (subst s t) (subst s u)
  | .left t => .left (subst s t)
  | .right t => .right (subst s t)
  | .oracle t => .oracle (subst s t)

def rename (r : α → β) : Term α → Term β := subst (.var ∘ r)

@[simp] theorem eval_subst (s : α → Term β)
    (g : ℕ → ℕ) (v : β → ℕ) (t : Term α) :
    (subst s t).eval g v = t.eval g (fun a => (s a).eval g v) := by
  induction t <;> simp_all [subst, eval]

@[simp] theorem eval_rename (r : α → β)
    (g : ℕ → ℕ) (v : β → ℕ) (t : Term α) :
    (rename r t).eval g v = t.eval g (v ∘ r) := by
  simp [rename, eval, Function.comp_def]

end Term

inductive Formula (N : ℕ) : Type → Type 1 where
  | equal {α : Type} : Term α → Term α → Formula N α
  | graph {α : Type} : Fin N → Term α → Term α → Formula N α
  | falsum {α : Type} : Formula N α
  | imp {α : Type} : Formula N α → Formula N α → Formula N α
  | all {α : Type} : Formula N (Option α) → Formula N α

namespace Formula

def extend (n : ℕ) (v : α → ℕ) : Option α → ℕ := fun a => a.elim n v

def eval (S : Set ℕ) (g : ℕ → ℕ) (v : α → ℕ) : Formula N α → Prop
  | .equal t u => t.eval g v = u.eval g v
  | .graph s t u => realGraph S s (t.eval g v) (u.eval g v)
  | .falsum => False
  | .imp φ ψ => eval S g v φ → eval S g v ψ
  | .all φ => ∀ n : ℕ, eval S g (extend n v) φ


def neg (φ : Formula N α) : Formula N α := .imp φ .falsum
def conj (φ ψ : Formula N α) : Formula N α := neg (.imp φ (neg ψ))
def ex (φ : Formula N (Option α)) : Formula N α := neg (.all (neg φ))

@[simp] theorem eval_conj (φ ψ : Formula N α) :
    (conj φ ψ).eval S g v ↔ φ.eval S g v ∧ ψ.eval S g v := by
  classical
  simp [conj, neg, eval]
@[simp] theorem eval_ex (φ : Formula N (Option α)) :
    (ex φ).eval S g v ↔ ∃ n : ℕ, φ.eval S g (extend n v) := by
  classical
  simp [ex, neg, eval]

end Formula
end TuringJump.Coding.OracleArithmetic.Graph
