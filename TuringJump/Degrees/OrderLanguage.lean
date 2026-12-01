module

public import TuringJump.Degrees.Join
public import TuringJump.OrderLanguage.Basic

/-! The pure order structure on the actual classical set-degree quotient. -/

public section

namespace TuringJump.ClassicalDegree

open FirstOrder FirstOrder.Language

instance : Language.order.Structure ClassicalDegree := Language.orderStructure _

instance : Language.order.OrderedStructure ClassicalDegree :=
  OrderLanguage.canonicalOrderedStructure _

/-- The pure-order join formula denotes the join constructed from classical sets. -/
@[simp] theorem realize_joinFormula (v : Fin 3 → ClassicalDegree) :
    OrderLanguage.joinFormula.Realize v ↔ v 2 = v 0 ⊔ v 1 := by
  rw [OrderLanguage.realize_joinFormula]
  constructor
  · rintro ⟨h0, h1, hleast⟩
    exact le_antisymm (hleast _ le_sup_left le_sup_right) (sup_le h0 h1)
  · rintro h
    rw [h]
    exact ⟨le_sup_left, le_sup_right, fun _ h0 h1 => sup_le h0 h1⟩

end TuringJump.ClassicalDegree
