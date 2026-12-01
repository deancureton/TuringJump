module

public import TuringJump.Coding.Primitive.Equations
public import TuringJump.Computability.DoubleJumpNormalForm

/-! # Fixed primitive oracle verifiers for the double-jump arithmetic lift -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.PrimitiveCode

open Encodable Forcing

/-- A primitive oracle evaluator for the finite Boolean table encoding. -/
noncomputable def finiteTestCode : PrimitiveCode :=
  comp (ofPrimrec FiniteOracleTest.primrec_encodedTableResult)
    (pair (pair left right)
      (comp oraclePrefixCode (ofPrimrec (Primrec.fst.comp FiniteOracleTest.primrec_readTest))))

theorem eval_finiteTestCode (g : ℕ → ℕ) (n : ℕ) :
    eval g finiteTestCode n =
      encode (FiniteOracleTest.eval (fun i => decide (g i = 1)) (FiniteOracleTest.readTest n)) := by
  simp [finiteTestCode,eval,eval_ofPrimrec,eval_oraclePrefixCode,
    FiniteOracleTest.encodedTableResult,FiniteOracleTest.eval,sequencePrefix,
    sequencePrefix,List.map_map,Function.comp_def]

noncomputable def matrixIndex (p : ℕ) : ℕ :=
  encode (DoubleJumpNormalForm.matrix p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2)

theorem primrec_matrixIndex : Primrec matrixIndex := by
  have ha : Primrec (fun p : ℕ => (p.unpair.1,(p.unpair.2.unpair.1,p.unpair.2.unpair.2))) :=
    (Primrec.fst.comp Primrec.unpair).pair
      (((Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)).pair
        ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)))
  have h := Primrec.encode.comp (DoubleJumpNormalForm.primrec_matrix.comp ha)
  exact h.of_eq (fun _ => rfl)

/-- Syntax fixed before the set oracle, uniform in program and both witnesses. -/
noncomputable def doubleJumpTestCode : PrimitiveCode :=
  comp finiteTestCode (ofPrimrec primrec_matrixIndex)

theorem eval_doubleJumpTestCode (A : Set ℕ) (e u v : ℕ) :
    eval (characteristic A) doubleJumpTestCode (Nat.pair e (Nat.pair u v)) =
      encode (FiniteOracleTest.eval (setReal A) (DoubleJumpNormalForm.matrix e u v)) := by
  have hbits : (fun i => decide (characteristic A i = 1)) = setReal A := by
    funext i
    simp [setReal]
  simp only [doubleJumpTestCode,eval,eval_ofPrimrec,eval_finiteTestCode,matrixIndex,
    Nat.unpair_pair,FiniteOracleTest.readTest_encode,hbits]

/-- The arithmetic lift uses one actual finite primitive oracle program, with only natural
quantifiers outside its total evaluation. -/
theorem not_mem_doubleJump_iff_primitive (A : Set ℕ) (e : ℕ) :
    e ∉ setJump (setJump A) ↔
      ∀ u, ∃ v, eval (characteristic A) doubleJumpTestCode (Nat.pair e (Nat.pair u v)) = 1 := by
  have hb (b : Bool) : encode b = 1 ↔ b = true := by cases b <;> decide
  simp only [eval_doubleJumpTestCode,hb]
  exact DoubleJumpNormalForm.not_mem_doubleJump_iff A e

end TuringJump.Coding.PrimitiveCode
