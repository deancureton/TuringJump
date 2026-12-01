module

public import TuringJump.Coding.ArithmeticCohen.ForcingTruth
public import TuringJump.Coding.OracleArithmetic.PrincipalMeetFormula

/-! Actual arithmetic Cohen cylinders for the original principal-meet equation. -/
@[expose] public section
namespace TuringJump.Coding.ArithmeticCohen
open OracleArithmetic Forcing

/-- Totality of all three original indices is part of the arithmetic syntax. -/
noncomputable def guardedPrincipalMeetFormula : ProgramFormula (Fin 3) :=
  .conj (totalIndexFormula (.var 0))
    (.conj (totalIndexFormula (.var 1))
      (.conj (totalIndexFormula (.var 2)) principalMeetIndexFormula))

theorem eval_guardedPrincipalMeetFormula (D : Set ℕ) (v : Fin 3 → ℕ) :
    guardedPrincipalMeetFormula.eval (PrimitiveCode.eval (characteristic D)) (characteristic D) v ↔
      TotalBinary D (v 0) ∧ TotalBinary D (v 1) ∧ TotalBinary D (v 2) ∧
      Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 0))) ∩
        Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 1))) =
          Set.Iic (ClassicalDegree.ofSet (indexedSet D (v 2))) := by
  rw [guardedPrincipalMeetFormula,Formula.eval_conj,eval_totalIndexFormula,
    Formula.eval_conj,eval_totalIndexFormula,Formula.eval_conj,eval_totalIndexFormula]
  apply and_congr_right
  intro h₀
  apply and_congr_right
  intro h₁
  apply and_congr_right
  intro h₂
  exact eval_principalMeetIndexFormula D v h₀ h₁ h₂


end TuringJump.Coding.ArithmeticCohen
