module

public import TuringJump.Models.Elementary.CommonExpandedHull
public import TuringJump.Models.SetForcing.ZFCExtension

/-! A mixed predicate interpretation for three set-coded preorders on
one common membership carrier. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder

def commonGroundPredicates (P : Fin 3 → ZFSet)
    (pre : ∀ i, Preorder (CodedCondition (P i))) (i : Fin 3) :
    ℕ → ZFSet → ZFSet → ZFSet → Prop :=
  @logicalClausePredicates (P i) (pre i)


end TuringJump.Models.SetForcing
