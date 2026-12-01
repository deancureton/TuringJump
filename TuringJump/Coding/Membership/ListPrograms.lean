module

public import TuringJump.Coding.Membership.Syntax
public import TuringJump.Coding.Primitive.Programs

/-! # Actual primitive programs for encoded satisfaction valuations -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax

theorem primrec_listOf : Primrec listOf :=
  Primrec.option_getD.comp Primrec.decode (.const [])

theorem primrec_consCode : Primrec₂ consCode :=
  Primrec.encode.comp (Primrec.list_cons.comp .fst (primrec_listOf.comp .snd))

theorem primrec_readCode : Primrec₂ readCode :=
  (Primrec.list_getD 0).comp (primrec_listOf.comp .fst) .snd

noncomputable def consProgram : PrimitiveCode :=
  .ofPrimrec (primrec_consCode.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))

noncomputable def readProgram : PrimitiveCode :=
  .ofPrimrec (primrec_readCode.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))


theorem primrec_largeTag : Primrec (fun n : ℕ => if 5 ≤ n then (1 : ℕ) else 0) :=
  Primrec.ite (Primrec.nat_le.comp (.const 5) .id) (.const 1) (.const 0)

end TuringJump.Coding.MembershipSyntax
