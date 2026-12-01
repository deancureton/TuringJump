module

public import TuringJump.Models.DefinableHierarchy.Ordinals

/-! Literal schema semantics and definable cuts for the actual class union. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open FirstOrder FirstOrder.Language
variable {B : ZFSet}


/-- The literal finite formula used for separation includes the domain guard. -/
def guardedFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Unit)) (a : Fin n) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  memFormula (Sum.inr ()) (Sum.inl a) ⊓ phi

/-- The literal finite formula used for replacement quantifies over the domain. -/
noncomputable def imageFormula {n : ℕ}
    (phi : membershipLanguage.Formula (Fin n ⊕ Fin 2)) (a : Fin n) :
    membershipLanguage.Formula (Fin n ⊕ Unit) :=
  (memFormula (Sum.inr ()) (Sum.inl (Sum.inl a)) ⊓
    binaryInstance phi (Sum.inl ∘ Sum.inl) (Sum.inr ()) (Sum.inl (Sum.inr ()))).iExs Unit


end TuringJump.Models.DefinableSubsets
