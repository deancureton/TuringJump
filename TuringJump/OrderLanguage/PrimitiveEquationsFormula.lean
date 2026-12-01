module

public import TuringJump.Coding.Primitive.Clauses

/-! # Actual finite pure-order formulas for primitive program equations -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode

noncomputable def clauseFormula {σ α : Type} (z : α)
    (d : Language.order.Formula (α ⊕ Unit))
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3)) (q : ClauseSyntax.Clause σ) :
    Language.order.Formula α :=
  ComputationTerm.allEquation z d f p q.2.1 q.2.2

noncomputable def clauseListFormula {σ α : Type} (z : α)
    (d : Language.order.Formula (α ⊕ Unit))
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3)) :
    List (ClauseSyntax.Clause σ) → Language.order.Formula α
  | [] => ⊤
  | q :: qs => clauseFormula z d f p q ⊓ clauseListFormula z d f p qs

theorem realize_clauseListFormula_on {σ α : Type} {M : Type*} [Language.order.Structure M]
    (z : α) (d : Language.order.Formula (α ⊕ Unit))
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (hd : ∀ y, d.Realize (Sum.elim w (fun _ => y)) ↔ ∃ n, y = E n)
    (F : σ → ℕ → ℕ)
    (hf : ∀ s a, (f s).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = E (b i)) ∧ b 1 = F s (b 0))
    (hp : ∀ a, p.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, a i = E (b i)) ∧ b 2 = Nat.pair (b 0) (b 1))
    (qs : List (ClauseSyntax.Clause σ)) :
    (clauseListFormula z d f p qs).Realize w ↔ ClauseSyntax.Satisfies F qs := by
  induction qs with
  | nil => simp [clauseListFormula,ClauseSyntax.Satisfies]
  | cons q qs ih =>
    simp only [clauseListFormula,Formula.realize_inf,ClauseSyntax.satisfies_cons,ih]
    exact and_congr
      (ComputationTerm.realize_allEquation_on z d f p w E hE hz hd F Nat.pair hf hp
        q.2.1 q.2.2) Iff.rfl

/-- This syntax is chosen before any oracle or function assignment. -/
noncomputable def primitiveEquationsFormula {α : Type} (c : Coding.PrimitiveCode) (z : α)
    (d : Language.order.Formula (α ⊕ Unit))
    (f : UnarySymbols c → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3)) : Language.order.Formula α :=
  clauseListFormula z d f p (clauses c)

theorem realize_primitiveEquationsFormula_on {α : Type} {M : Type*} [Language.order.Structure M]
    (c : Coding.PrimitiveCode) (z : α) (d : Language.order.Formula (α ⊕ Unit))
    (f : UnarySymbols c → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (hd : ∀ y, d.Realize (Sum.elim w (fun _ => y)) ↔ ∃ n, y = E n)
    (g : ℕ → ℕ) (F : Assignment c)
    (hf : ∀ s a, (f s).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = E (b i)) ∧
        b 1 = semanticAssignment c g F s (b 0))
    (hp : ∀ a, p.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, a i = E (b i)) ∧ b 2 = Nat.pair (b 0) (b 1)) :
    (primitiveEquationsFormula c z d f p).Realize w ↔ Equations c g F := by
  exact (realize_clauseListFormula_on z d f p w E hE hz hd
    (semanticAssignment c g F) hf hp (clauses c)).trans (satisfies_clauses_iff c g F)

end TuringJump.OrderLanguage
