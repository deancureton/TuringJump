module

public import TuringJump.Coding.Binary.PrefixDegree
public import TuringJump.Coding.Insertion.FunctionalPrograms

/-! Actual fixed programs absorb an original finite prefix while retaining the same base column
and the same original functional. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric
open RelativeCode

theorem primrec_prefixSelect (p : List Bool) : Primrec (fun k : ℕ =>
    if k.unpair.1 < p.length then
      (bif p.getD k.unpair.1 false then 1 else 0) else k.unpair.2) :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair) (.const p.length))
    (Primrec.cond ((Primrec.list_getD false).comp (.const p) (Primrec.fst.comp Primrec.unpair))
      (.const 1) (.const 0)) (Primrec.snd.comp Primrec.unpair)

/-- Fixed characteristic-prefix computation. Its oracle query is total for
every original characteristic oracle, including when the prefix is empty. -/
noncomputable def prependOracleCode (p : List Bool) : RelativeCode :=
  .comp (.ofPrimrec (primrec_prefixSelect p))
    (.pair (.ofPrimrec Primrec.id)
      (.comp .oracle (.ofPrimrec (Primrec.nat_sub.comp .id (.const p.length)))))

theorem eval_prependOracleCode (p : List Bool) (G : Set ℕ) :
    RelativeCode.eval (oracle G) (prependOracleCode p) = oracle (prependSet p G) := by
  funext n
  simp [prependOracleCode,RelativeCode.eval,Seq.seq,Part.bind_eq_bind,TuringJump.oracle]
  classical
  by_cases hn : n < p.length
  · cases he : p[n] <;> simp [characteristic,prependSet,hn,he]
  · by_cases hm : n-p.length ∈ G <;> simp [characteristic,prependSet,hn,setReal,hm]

/-- Retain the entire original A column and prepend only the original G. -/
noncomputable def prependSourceCode (p : List Bool) : RelativeCode :=
  InsertionFunctional.joinPrograms leftOracleCode
    (.subst rightOracleCode (prependOracleCode p))

theorem eval_prependSourceCode (p : List Bool) (A G : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A G)) (prependSourceCode p) =
      oracle (setJoin A (prependSet p G)) := by
  apply InsertionFunctional.eval_joinPrograms
  · exact eval_leftOracleCode A G
  · rw [eval_subst,eval_rightOracleCode,eval_prependOracleCode]

/-- One fixed absorption code for each original p and c, chosen before A/G. -/
noncomputable def prependFunctionalCode (p : List Bool) (c : RelativeCode) : RelativeCode :=
  .subst (prependSourceCode p) c

theorem eval_prependFunctionalCode (p : List Bool) (c : RelativeCode) (A G : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A G)) (prependFunctionalCode p c) =
      RelativeCode.eval (oracle (setJoin A (prependSet p G))) c := by
  rw [prependFunctionalCode,eval_subst,eval_prependSourceCode]

end TuringJump.Coding.BinaryGeneric
