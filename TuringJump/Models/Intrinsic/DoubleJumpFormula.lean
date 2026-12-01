module

public import TuringJump.Models.Intrinsic.OracleEvaluationFormula
public import TuringJump.Models.Arithmetic.Reduction

/-! # Intrinsic set second jump in finite membership syntax -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode Reduction

namespace IntrinsicDoubleJump


/-- The two finite witnesses are pair(u,v) and pair(e,pair(u,v)). -/
noncomputable def testFormula {α : Type} (ω z o a m X e u v : α) :
    membershipLanguage.Formula α :=
  ((numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl u) (Sum.inl v) (Sum.inr (0 : Fin 2))) ⊓
    (numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inl e) (Sum.inr 0) (Sum.inr 1) ⊓
    intrinsicOracleEvaluationFormula doubleJumpTestCode (Sum.inl X) (Sum.inr 1)
      (Sum.inl o))).iExs (Fin 2)


noncomputable def witnessFormula {α : Type} (ω z o a m X e u : α) :
    membershipLanguage.Formula α :=
  numberEx ω (testFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a)
    (Sum.inl m) (Sum.inl X) (Sum.inl e) (Sum.inl u) (Sum.inr ()))

noncomputable def nonmembershipFormula {α : Type} (ω z o a m X e : α) :
    membershipLanguage.Formula α :=
  numberAll ω (witnessFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a)
    (Sum.inl m) (Sum.inl X) (Sum.inl e) (Sum.inr ()))


end IntrinsicDoubleJump
open IntrinsicDoubleJump

/-- Both target membership bits are tested, for every standard natural. -/
noncomputable def doubleJumpWithArithmeticFormula {α : Type} (ω z o a m X Y : α) :
    membershipLanguage.Formula α :=
  numberAll ω ((memFormula (Sum.inr ()) (Sum.inl Y)).iff
    (nonmembershipFormula (Sum.inl ω) (Sum.inl z) (Sum.inl o) (Sum.inl a)
      (Sum.inl m) (Sum.inl X) (Sum.inr ())).not)


/-- Only the two original real objects are free. All arithmetic data and the
output-one witness are bound and forced by literal finite formulas. -/
noncomputable def intrinsicDoubleJumpFormula {α : Type} (X Y : α) :
    membershipLanguage.Formula α :=
  ((arithmeticGraphAxiomsFormula (Sum.inr (0 : Fin 5)) (Sum.inr 1) (Sum.inr 3) (Sum.inr 4) ⊓
    setSuccessorFormula (Sum.inr 1) (Sum.inr 2)) ⊓
    doubleJumpWithArithmeticFormula (Sum.inr 0) (Sum.inr 1) (Sum.inr 2) (Sum.inr 3) (Sum.inr 4)
      (Sum.inl X) (Sum.inl Y)).iExs (Fin 5)


end TuringJump.Models
