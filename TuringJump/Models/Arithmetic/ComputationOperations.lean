module

public import TuringJump.Models.Arithmetic.PrimitiveEvaluation
public import TuringJump.Models.Elementary.RealTrace

/-! # An ordered-pair formula for the standard membership structure -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode


def pairObjectFormula {α : Type} (x y p : α) : membershipLanguage.Formula α :=
  (pairGraphB 0 1 2).toFormula.relabel (Sum.elim Empty.elim ![x,y,p])

theorem realize_pairObjectFormula {α : Type} (x y p : α) (v : α → SetUniverse) :
    (pairObjectFormula x y p).Realize v ↔
      (v p).value = ZFSet.pair (v x).value (v y).value := by
  rw [pairObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  exact pairGraphB_realize _ _ _ _ _


end TuringJump.Models
