module

public import TuringJump.Coding.OracleArithmetic.IndexFormula
public import TuringJump.Coding.OracleArithmetic.IndexMaps
public import TuringJump.Coding.Index.Join

/-! Literal finite terms for all numeric index maps used by persistence.
Dynamic family/program indices remain natural variables, never program symbols. -/

@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

noncomputable def unaryTerm {f : ℕ → ℕ} (hf : Primrec f) (t : ProgramTerm α) : ProgramTerm α :=
  .program (PrimitiveCode.ofPrimrec hf) t

noncomputable def binaryTerm {f : ℕ × ℕ → ℕ} (hf : Primrec f)
    (t u : ProgramTerm α) : ProgramTerm α :=
  .program (PrimitiveCode.ofPrimrec (hf.comp Primrec.unpair)) (.pair t u)

@[simp] theorem eval_unaryTerm {f : ℕ → ℕ} (hf : Primrec f) (B : Set ℕ)
    (v : α → ℕ) (t : ProgramTerm α) :
    (unaryTerm hf t).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v =
      f (t.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) := by
  simp [unaryTerm,Term.eval,PrimitiveCode.eval_ofPrimrec]

@[simp] theorem eval_binaryTerm {f : ℕ × ℕ → ℕ} (hf : Primrec f) (B : Set ℕ)
    (v : α → ℕ) (t u : ProgramTerm α) :
    (binaryTerm hf t u).eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v =
      f (t.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v,
        u.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) := by
  simp [binaryTerm,Term.eval,PrimitiveCode.eval_ofPrimrec]

noncomputable def inputIndexTerm (e : ProgramTerm α) : ProgramTerm α := unaryTerm primrec_liftInputIndex e
noncomputable def towerIndexTerm (e : ProgramTerm α) : ProgramTerm α := unaryTerm primrec_liftTowerIndex e
noncomputable def componentTerm (e i : ProgramTerm α) : ProgramTerm α := binaryTerm primrec_componentIndex e i
noncomputable def joinTerm (e f : ProgramTerm α) : ProgramTerm α := binaryTerm primrec_joinIndex e f
noncomputable def substituteTerm (e q : ProgramTerm α) : ProgramTerm α :=
  binaryTerm RelativeCode.primrec_substIndex2 e q


end TuringJump.Coding.OracleArithmetic
