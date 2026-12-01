module

public import TuringJump.OrderLanguage.Basic

/-!
# Minimal new common lower bounds in the pure order language

The formulas below specify predicates only. They neither construct antichain codes
nor assert the existence of parameters realizing a prescribed set.
-/

public section

namespace TuringJump.OrderLanguage

open FirstOrder FirstOrder.Language

/-- `x ≤ a ⊔ y`, with the join replaced by an existential least-upper-bound witness.
The free variables are `x,a,y`. -/
private def leSupFormula : Language.order.Formula (Fin 3) :=
  ((BoundedFormula.relabel (fun i : Fin 3 =>
      if i = 0 then Sum.inl 1 else if i = 1 then Sum.inl 2 else Sum.inr 0)
      joinFormula) ⊓
    (Term.var (Sum.inl 0)).le (Term.var (Sum.inr 0))).ex

/-- `P(g₀,g₁,y)`: a common lower bound of `g₀ ⊔ y,g₁ ⊔ y` not below `y`.
Free variables are `g₀,g₁,y`, in that order. -/
def commonFormula : Language.order.Formula (Fin 3) :=
  ((BoundedFormula.relabel (fun i : Fin 3 =>
      if i = 0 then Sum.inr 0 else if i = 1 then Sum.inl 0 else Sum.inl 2)
      leSupFormula) ⊓
    ((BoundedFormula.relabel (fun i : Fin 3 =>
      if i = 0 then Sum.inr 0 else if i = 1 then Sum.inl 1 else Sum.inl 2)
      leSupFormula) ⊓
      ((Term.var (Sum.inr 0)).le (Term.var (Sum.inl 2))).not)).ex

/-- Minimal `P` elements below `q`. Free variables are `q,g₀,g₁,y`.
Minimality tests `P` separately at each smaller element; no monotonicity is assumed. -/
def antiFormula : Language.order.Formula (Fin 4) :=
  (Term.var (Sum.inl 3)).le (Term.var (Sum.inl 0)) ⊓
    ((BoundedFormula.relabel (fun i : Fin 3 =>
        if i = 0 then Sum.inl 1 else if i = 1 then Sum.inl 2 else Sum.inl 3)
        commonFormula) ⊓
      ((Term.var (Sum.inr 0)).le (Term.var (Sum.inl 3)) |>.imp
        ((BoundedFormula.relabel (fun i : Fin 3 =>
            if i = 0 then Sum.inl 1 else if i = 1 then Sum.inl 2 else Sum.inr 0)
            commonFormula).imp
          ((Term.var (Sum.inl 3)).le (Term.var (Sum.inr 0))))).all)

variable {M : Type*} [SemilatticeSup M] [Language.order.Structure M]
  [Language.order.OrderedStructure M]

private theorem realize_leSupFormula (v : Fin 3 → M) :
    leSupFormula.Realize v ↔ v 0 ≤ v 1 ⊔ v 2 := by
  have hempty (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  have hj (f : Fin 3 → M) : joinFormula.Realize f ↔ f 2 = f 0 ⊔ f 1 := by
    rw [realize_joinFormula]
    constructor
    · rintro ⟨ha, hb, hc⟩
      exact le_antisymm (hc _ le_sup_left le_sup_right) (sup_le ha hb)
    · rintro h
      rw [h]
      exact ⟨le_sup_left, le_sup_right, fun _ ha hb => sup_le ha hb⟩
  simp only [Formula.Realize] at hj
  simp [leSupFormula, Formula.Realize, Fin.snoc, Function.comp_def, hempty, hj]

theorem realize_commonFormula (v : Fin 3 → M) :
    commonFormula.Realize v ↔
      ∃ z, z ≤ v 0 ⊔ v 2 ∧ z ≤ v 1 ⊔ v 2 ∧ ¬ z ≤ v 2 := by
  have hempty (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  have hs := @realize_leSupFormula M _ _ _
  simp only [Formula.Realize] at hs
  simp [commonFormula, Formula.Realize, Fin.snoc, Function.comp_def, hempty, hs]

theorem realize_antiFormula (v : Fin 4 → M) :
    antiFormula.Realize v ↔
      v 3 ≤ v 0 ∧
      (∃ z, z ≤ v 1 ⊔ v 3 ∧ z ≤ v 2 ⊔ v 3 ∧ ¬ z ≤ v 3) ∧
      ∀ w, w ≤ v 3 →
        (∃ z, z ≤ v 1 ⊔ w ∧ z ≤ v 2 ⊔ w ∧ ¬ z ≤ w) → v 3 ≤ w := by
  have hempty (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  have hc := @realize_commonFormula M _ _ _
  simp only [Formula.Realize] at hc
  simp [antiFormula, Formula.Realize, Fin.snoc, Function.comp_def, hempty, hc]


/-- Exact minimality semantics; no antichain coding realization is asserted. -/
theorem realize_antiFormula_orderStructure {M : Type*} [SemilatticeSup M]
    (v : Fin 4 → M) :
    letI := Language.orderStructure M
    antiFormula.Realize v ↔
      v 3 ≤ v 0 ∧
      (∃ z, z ≤ v 1 ⊔ v 3 ∧ z ≤ v 2 ⊔ v 3 ∧ ¬ z ≤ v 3) ∧
      ∀ w, w ≤ v 3 →
        (∃ z, z ≤ v 1 ⊔ w ∧ z ≤ v 2 ⊔ w ∧ ¬ z ≤ w) → v 3 ≤ w := by
  let := Language.orderStructure M
  let := canonicalOrderedStructure M
  exact realize_antiFormula v

end TuringJump.OrderLanguage
