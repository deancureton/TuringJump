module

public import Mathlib.ModelTheory.Order

/-!
# Parameter-free order formulas

These formulas use only the relation `≤`, with no named domain elements.
They describe least upper bounds and greatest elements of definable sets;
they do not assert that such elements exist.
-/

public section

namespace TuringJump.OrderLanguage

open FirstOrder FirstOrder.Language

/-- `joinFormula(x,y,z)` says that `z` is the least upper bound of `x,y`. -/
def joinFormula : Language.order.Formula (Fin 3) :=
  (Term.var (Sum.inl 0)).le (Term.var (Sum.inl 2)) ⊓
  ((Term.var (Sum.inl 1)).le (Term.var (Sum.inl 2)) ⊓
    ((Term.var (Sum.inl 0)).le (Term.var (Sum.inr 0)) |>.imp
      ((Term.var (Sum.inl 1)).le (Term.var (Sum.inr 0)) |>.imp
        ((Term.var (Sum.inl 2)).le (Term.var (Sum.inr 0))))).all)


variable {M : Type*} [PartialOrder M] [Language.order.Structure M]
  [Language.order.OrderedStructure M]

@[simp]
theorem realize_joinFormula (v : Fin 3 → M) :
    joinFormula.Realize v ↔
      v 0 ≤ v 2 ∧ v 1 ≤ v 2 ∧ ∀ w, v 0 ≤ w → v 1 ≤ w → v 2 ≤ w := by
  simp [joinFormula, Formula.Realize, Fin.snoc]


/-- The canonical interpretation of the order language is compatible with `≤`. -/
theorem canonicalOrderedStructure (M : Type*) [LE M] :
    @Language.order.OrderedStructure M _ _ (Language.orderStructure M) := by
  let := Language.orderStructure M
  exact ⟨fun _ => Iff.rfl⟩


end TuringJump.OrderLanguage
