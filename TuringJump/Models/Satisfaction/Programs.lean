module

public import TuringJump.Coding.Membership.TruthNumeric
public import TuringJump.Models.Intrinsic.OracleEvaluationFormula
public import TuringJump.Models.Arithmetic.RelationGraphs

/-! # Primitive programs for encoded satisfaction

Programs implementing the four operations used by encoded satisfaction,
with their evaluation equations. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language OrderLanguage
open Coding Coding.PrimitiveCode Coding.MembershipSyntax

noncomputable def truthProgram (i : Fin 4) : PrimitiveCode :=
  if i = 0 then .succ else if i = 1 then readProgram else if i = 2 then consProgram
  else .ofPrimrec primrec_largeTag

theorem eval_truthProgram (g : ℕ → ℕ) (i : Fin 4) (n : ℕ) :
    eval g (truthProgram i) n = truthOperations i n := by
  fin_cases i <;> simp [truthProgram,truthOperations,readProgram,consProgram,eval,
    eval_ofPrimrec]


end TuringJump.Models
