module

public import TuringJump.Cohen.Insertion.Basic

/-! Fixed original source5.5 functional programs on one four-column oracle. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.InsertionFunctional
open RelativeCode CohenInsertion

theorem primrec_joinSelect : Primrec (fun k : ℕ =>
    bif k.unpair.1.bodd then k.unpair.2.unpair.2 else k.unpair.2.unpair.1) :=
  Primrec.cond (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

/-- Combine two actual total characteristic computations in the original
even/odd set-join convention. The program is independent of every oracle. -/
noncomputable def joinPrograms (c d : RelativeCode) : RelativeCode :=
  .comp (.ofPrimrec primrec_joinSelect)
    (.pair (.ofPrimrec Primrec.id)
      (.pair (.comp c (.ofPrimrec Primrec.nat_div2))
        (.comp d (.ofPrimrec Primrec.nat_div2))))

theorem eval_joinPrograms (g : ℕ →. ℕ) (c d : RelativeCode) (X Y : Set ℕ)
    (hc : RelativeCode.eval g c = oracle X)
    (hd : RelativeCode.eval g d = oracle Y) :
    RelativeCode.eval g (joinPrograms c d) = oracle (setJoin X Y) := by
  funext n
  have hc' : RelativeCode.eval g c = fun k => Part.some (characteristic X k) := hc
  have hd' : RelativeCode.eval g d = fun k => Part.some (characteristic Y k) := hd
  simp [joinPrograms,RelativeCode.eval,hc',hd',Seq.seq,Part.bind_eq_bind,Bool.cond_eq_ite,
    TuringJump.oracle,characteristic_setJoin]

noncomputable def baseCode : RelativeCode := leftOracleCode
noncomputable def tailCode : RelativeCode := rightOracleCode
noncomputable def sourceCode : RelativeCode := .subst tailCode leftOracleCode
noncomputable def masksCode : RelativeCode := .subst tailCode rightOracleCode
noncomputable def leftMaskCode : RelativeCode := .subst masksCode leftOracleCode
noncomputable def rightMaskCode : RelativeCode := .subst masksCode rightOracleCode

@[simp] theorem eval_baseCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) baseCode = oracle A :=
  eval_leftOracleCode _ _

@[simp] theorem eval_sourceCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) sourceCode = oracle Y := by
  simp [sourceCode,tailCode]

@[simp] theorem eval_leftMaskCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) leftMaskCode = oracle G := by
  simp [leftMaskCode,masksCode,tailCode]

@[simp] theorem eval_rightMaskCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) rightMaskCode = oracle H := by
  simp [rightMaskCode,masksCode,tailCode]

noncomputable def leftInsertCode : RelativeCode :=
  .subst (joinPrograms sourceCode leftMaskCode) insertCode

noncomputable def rightInsertCode : RelativeCode :=
  .subst (joinPrograms sourceCode rightMaskCode) insertCode

@[simp] theorem eval_leftInsertCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) leftInsertCode =
      oracle (insertSet Y G) := by
  rw [leftInsertCode,eval_subst,eval_joinPrograms _ _ _ Y G
    (eval_sourceCode A Y G H) (eval_leftMaskCode A Y G H)]
  funext n
  exact eval_insertCode Y G n

@[simp] theorem eval_rightInsertCode (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) rightInsertCode =
      oracle (insertSet Y H) := by
  rw [rightInsertCode,eval_subst,eval_joinPrograms _ _ _ Y H
    (eval_sourceCode A Y G H) (eval_rightMaskCode A Y G H)]
  funext n
  exact eval_insertCode Y H n

/-- The left source5.5 image join, for the same given original functional c. -/
noncomputable def leftImageCode (c : RelativeCode) : RelativeCode :=
  joinPrograms (.subst (joinPrograms baseCode leftInsertCode) c)
    (.subst (joinPrograms baseCode leftMaskCode) c)

/-- The right source5.5 image join, using the same original Y and functional c. -/
noncomputable def rightImageCode (c : RelativeCode) : RelativeCode :=
  joinPrograms (.subst (joinPrograms baseCode rightInsertCode) c)
    (.subst (joinPrograms baseCode rightMaskCode) c)

/-- The source image uses precisely the original A joined with original Y. -/
noncomputable def sourceImageCode (c : RelativeCode) : RelativeCode :=
  .subst (joinPrograms baseCode sourceCode) c

theorem eval_leftImageCode (c : RelativeCode) (A Y G H P Q : Set ℕ)
    (hP : RelativeCode.eval (oracle (setJoin A (insertSet Y G))) c = oracle P)
    (hQ : RelativeCode.eval (oracle (setJoin A G)) c = oracle Q) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) (leftImageCode c) =
      oracle (setJoin P Q) := by
  apply eval_joinPrograms
  · rw [eval_subst,eval_joinPrograms _ _ _ A (insertSet Y G)
      (eval_baseCode A Y G H) (eval_leftInsertCode A Y G H)]
    exact hP
  · rw [eval_subst,eval_joinPrograms _ _ _ A G
      (eval_baseCode A Y G H) (eval_leftMaskCode A Y G H)]
    exact hQ

theorem eval_rightImageCode (c : RelativeCode) (A Y G H P Q : Set ℕ)
    (hP : RelativeCode.eval (oracle (setJoin A (insertSet Y H))) c = oracle P)
    (hQ : RelativeCode.eval (oracle (setJoin A H)) c = oracle Q) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) (rightImageCode c) =
      oracle (setJoin P Q) := by
  apply eval_joinPrograms
  · rw [eval_subst,eval_joinPrograms _ _ _ A (insertSet Y H)
      (eval_baseCode A Y G H) (eval_rightInsertCode A Y G H)]
    exact hP
  · rw [eval_subst,eval_joinPrograms _ _ _ A H
      (eval_baseCode A Y G H) (eval_rightMaskCode A Y G H)]
    exact hQ

theorem eval_sourceImageCode (c : RelativeCode) (A Y G H P : Set ℕ)
    (hP : RelativeCode.eval (oracle (setJoin A Y)) c = oracle P) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) (sourceImageCode c) =
      oracle P := by
  rw [sourceImageCode,eval_subst,eval_joinPrograms _ _ _ A Y
    (eval_baseCode A Y G H) (eval_sourceCode A Y G H)]
  exact hP

end TuringJump.Coding.InsertionFunctional
