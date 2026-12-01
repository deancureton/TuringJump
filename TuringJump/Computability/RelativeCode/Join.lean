module

public import TuringJump.Computability.RelativeCode.UniformInterpreter
public import TuringJump.Degrees.Join

/-! # Fixed programs for both columns of a characteristic join -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.RelativeCode

/-- Primitive arithmetic compiled once, before choosing any oracle. -/
noncomputable def ofPrimrec {f : ℕ → ℕ} (hf : Primrec f) : RelativeCode :=
  ofPartrec (Partrec.nat_iff.mp hf.to_comp)

@[simp] theorem eval_ofPrimrec {f : ℕ → ℕ} (hf : Primrec f) (g : ℕ →. ℕ) (n : ℕ) :
    eval g (ofPrimrec hf) n = Part.some (f n) := by
  rw [ofPrimrec, eval_ofPartrec]
  rfl

theorem primrec_joinEven : Primrec (fun n : ℕ => 2 * n) :=
  Primrec.nat_mul.comp (.const 2) .id

theorem primrec_joinOdd : Primrec (fun n : ℕ => 2 * n + 1) :=
  Primrec.nat_add.comp primrec_joinEven (.const 1)

/-- One query to the even column of a join. -/
noncomputable def leftOracleCode : RelativeCode := comp oracle (ofPrimrec primrec_joinEven)

/-- One query to the odd column of a join. -/
noncomputable def rightOracleCode : RelativeCode := comp oracle (ofPrimrec primrec_joinOdd)

@[simp] theorem eval_leftOracleCode (A B : Set ℕ) :
    eval (TuringJump.oracle (setJoin A B)) leftOracleCode = TuringJump.oracle A := by
  funext n
  simp only [leftOracleCode, eval, eval_ofPrimrec, Part.bind_eq_bind, Part.bind_some]
  simp [TuringJump.oracle]

@[simp] theorem eval_rightOracleCode (A B : Set ℕ) :
    eval (TuringJump.oracle (setJoin A B)) rightOracleCode = TuringJump.oracle B := by
  funext n
  simp only [rightOracleCode, eval, eval_ofPrimrec, Part.bind_eq_bind, Part.bind_some]
  simp [TuringJump.oracle]

/-- Substitute a fixed code for the left oracle column, uniformly in the
arbitrary other column. -/
@[simp] theorem eval_leftSubst (A B : Set ℕ) (c : RelativeCode) :
    eval (TuringJump.oracle (setJoin A B)) (subst leftOracleCode c) =
      eval (TuringJump.oracle A) c := by
  rw [eval_subst, eval_leftOracleCode]

@[simp] theorem eval_rightSubst (A B : Set ℕ) (c : RelativeCode) :
    eval (TuringJump.oracle (setJoin A B)) (subst rightOracleCode c) =
      eval (TuringJump.oracle B) c := by
  rw [eval_subst, eval_rightOracleCode]

end TuringJump.RelativeCode
