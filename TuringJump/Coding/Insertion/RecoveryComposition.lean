module

public import TuringJump.Coding.Insertion.RecoveryProgram

/-! Actual substitution programs in the original joined input oracle. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.RelativeCode

/-- Join two programs using explicit parity arithmetic. Both branches are
queried; the evaluation lemma therefore assumes their total oracle values. -/
noncomputable def joinPrograms (a b : RelativeCode) : RelativeCode :=
  .comp (ofPrimrec CohenInsertion.primrec_pickBit)
    (.pair (ofPrimrec (Primrec.nat_mod.comp .id (.const 2)))
      (.pair (.comp b (ofPrimrec Primrec.nat_div2))
        (.comp a (ofPrimrec Primrec.nat_div2))))

theorem eval_joinPrograms (g : ℕ →. ℕ) (a b : RelativeCode) (A B : Set ℕ)
    (ha : a.eval g = TuringJump.oracle A) (hb : b.eval g = TuringJump.oracle B) :
    (joinPrograms a b).eval g = TuringJump.oracle (setJoin A B) := by
  funext n
  simp only [joinPrograms, eval, eval_ofPrimrec, ha, hb]
  change _ = Part.some (characteristic (setJoin A B) n)
  simp only [TuringJump.oracle, Part.bind_eq_bind, Part.bind_some, Seq.seq, Functor.map, Part.map_some]
  simp only [eval_ofPrimrec, Nat.unpair_pair]
  rw [characteristic_setJoin]
  have hn := Nat.mod_two_of_bodd n
  cases h : n.bodd <;> simp_all

end TuringJump.RelativeCode

namespace TuringJump.Coding
open RelativeCode CohenInsertion

noncomputable def sourceStreamCode : RelativeCode :=
  .comp rightOracleCode (ofPrimrec primrec_joinEven)

noncomputable def maskStreamCode : RelativeCode :=
  .comp rightOracleCode (ofPrimrec primrec_joinOdd)

noncomputable def complementSourceStreamCode : RelativeCode :=
  .comp (ofPrimrec (Primrec.nat_sub.comp (.const 1) .id))
    sourceStreamCode

@[simp] theorem eval_sourceStreamCode (P H : Set ℕ) :
    sourceStreamCode.eval (oracle (setJoin P H)) = oracle (evenPart H) := by
  funext n
  simp only [sourceStreamCode, eval, eval_ofPrimrec, eval_rightOracleCode,
    Part.bind_eq_bind, Part.bind_some]
  rfl

@[simp] theorem eval_maskStreamCode (P H : Set ℕ) :
    maskStreamCode.eval (oracle (setJoin P H)) = oracle (oddPart H) := by
  funext n
  simp only [maskStreamCode, eval, eval_ofPrimrec, eval_rightOracleCode,
    Part.bind_eq_bind, Part.bind_some]
  rfl

@[simp] theorem eval_complementSourceStreamCode (P H : Set ℕ) :
    complementSourceStreamCode.eval (oracle (setJoin P H)) = oracle (evenPart H)ᶜ := by
  funext n
  simp only [complementSourceStreamCode, eval, eval_sourceStreamCode]
  change (Part.some (characteristic (evenPart H) n)).bind _ = _
  simp only [Part.bind_some, eval_ofPrimrec]
  classical
  by_cases hn : n ∈ evenPart H <;> simp [oracle, characteristic, hn]

noncomputable def sourceInputCode : RelativeCode :=
  joinPrograms leftOracleCode sourceStreamCode

noncomputable def insertionStreamCode : RelativeCode :=
  subst (joinPrograms sourceStreamCode maskStreamCode) insertCode

noncomputable def complementaryInsertionStreamCode : RelativeCode :=
  subst (joinPrograms complementSourceStreamCode maskStreamCode) insertCode

noncomputable def insertionInputCode : RelativeCode :=
  joinPrograms leftOracleCode insertionStreamCode

noncomputable def complementaryInsertionInputCode : RelativeCode :=
  joinPrograms leftOracleCode complementaryInsertionStreamCode

@[simp] theorem eval_sourceInputCode (P H : Set ℕ) :
    sourceInputCode.eval (oracle (setJoin P H)) = oracle (setJoin P (evenPart H)) :=
  eval_joinPrograms _ _ _ _ _ (eval_leftOracleCode P H) (eval_sourceStreamCode P H)

@[simp] theorem eval_insertionStreamCode (P H : Set ℕ) :
    insertionStreamCode.eval (oracle (setJoin P H)) =
      oracle (insertSet (evenPart H) (oddPart H)) := by
  rw [insertionStreamCode, eval_subst,
    eval_joinPrograms _ _ _ _ _ (eval_sourceStreamCode P H) (eval_maskStreamCode P H)]
  funext n
  exact eval_insertCode _ _ n

@[simp] theorem eval_complementaryInsertionStreamCode (P H : Set ℕ) :
    complementaryInsertionStreamCode.eval (oracle (setJoin P H)) =
      oracle (insertSet (evenPart H)ᶜ (oddPart H)) := by
  rw [complementaryInsertionStreamCode, eval_subst,
    eval_joinPrograms _ _ _ _ _ (eval_complementSourceStreamCode P H) (eval_maskStreamCode P H)]
  funext n
  exact eval_insertCode _ _ n

@[simp] theorem eval_insertionInputCode (P H : Set ℕ) :
    insertionInputCode.eval (oracle (setJoin P H)) =
      oracle (setJoin P (insertSet (evenPart H) (oddPart H))) :=
  eval_joinPrograms _ _ _ _ _ (eval_leftOracleCode P H) (eval_insertionStreamCode P H)

@[simp] theorem eval_complementaryInsertionInputCode (P H : Set ℕ) :
    complementaryInsertionInputCode.eval (oracle (setJoin P H)) =
      oracle (setJoin P (insertSet (evenPart H)ᶜ (oddPart H))) :=
  eval_joinPrograms _ _ _ _ _ (eval_leftOracleCode P H) (eval_complementaryInsertionStreamCode P H)

noncomputable def composedInsertionLeftCode (c : RelativeCode) : RelativeCode :=
  subst sourceInputCode c

noncomputable def composedInsertionRightCode (c r : RelativeCode) : RelativeCode :=
  subst (joinPrograms (subst insertionInputCode c) (subst complementaryInsertionInputCode c)) r

/-- Only the representation at the actual source is needed. -/
theorem eval_composedInsertionLeftCode (c : RelativeCode) (P H : Set ℕ)
    (A : Set ℕ) (hEval : c.eval (oracle (setJoin P (evenPart H))) = oracle A) :
    (composedInsertionLeftCode c).eval (oracle (setJoin P H)) = oracle A := by
  simpa [composedInsertionLeftCode] using hEval

/-- This is an equality of partial functions: convergence of recovery is not
assumed, nor is representation away from the two actual insertion inputs. -/
theorem eval_composedInsertionRightCode (c r : RelativeCode) (P H A B : Set ℕ)
    (ha : c.eval (oracle (setJoin P (insertSet (evenPart H) (oddPart H)))) = oracle A)
    (hb : c.eval (oracle (setJoin P (insertSet (evenPart H)ᶜ (oddPart H)))) = oracle B) :
    (composedInsertionRightCode c r).eval (oracle (setJoin P H)) =
      r.eval (oracle (setJoin A B)) := by
  rw [composedInsertionRightCode, eval_subst]
  congr 1
  apply eval_joinPrograms
  · simpa using ha
  · simpa using hb

end TuringJump.Coding
