module

public import TuringJump.OrderLanguage.DoubleJumpAssignmentFormula

/-! Actual persistent native double-jump witnesses extracted from the binary
candidate. No global extension or invariance theorem is presumed. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding ClassicalDegree Coding.MembershipSyntax

/-- Original graph entries have original real representatives. -/
theorem NativeAssignmentData.real_of_graph
    {d : RelationCode 1} (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) {E : ℕ ≃ DecodedDomain d}
    {b : AssignmentBundle → ClassicalDegree} (B : NativeAssignmentData d E b)
    (hTyped : (bundledAssignmentFormula d s a m z b).Realize id)
    (u y : ClassicalDegree) (hG : decodedBinary (assignmentBinary b 3) u y) :
    ∃ x : AbstractDegree.Real (assignmentRelation d E b) B.omega, u = (E x.val).val := by
  have hAssignment := (Formula.realize_inf.mp (Formula.realize_inf.mp hTyped).2).2
  have hreal := ((realize_assignmentFormula d (assignmentBinary b 0)
    (assignmentUnary b 1) (assignmentBinary b 3)).mp hAssignment).1 u y hG |>.1
  let := natMembershipStructure (assignmentRelation d E b)
  obtain ⟨i,hi,hr⟩ := (realize_interpretedRealFormula (assignmentRelation d E b)
    (fun _ => Iff.rfl) d (assignmentBinary b 0) E (fun _ _ => Iff.rfl)
    B.standard B.extensional u).mp hreal
  exact ⟨⟨i,hr⟩,hi⟩

/-- Every satisfying candidate pair is the image of an actual native double-
jump pair under an actual persistent automorphism of a countable jump ideal. -/
theorem doubleJumpAssignmentFormula_persistent_witness
    (v : Fin 2 → ClassicalDegree) (h : doubleJumpAssignmentFormula.Realize v) :
    ∃ I : Order.Ideal ClassicalDegree,
      (I : Set ClassicalDegree).Countable ∧ (∀ x ∈ I, jump x ∈ I) ∧
      ∃ rho : I ≃o I, Persistent rho ∧
      ∃ x y : I, y.val = jump (jump x.val) ∧ (rho x).val = v 0 ∧ (rho y).val = v 1 := by
  obtain ⟨w,name,hExt,hG₀,hG₁,hDJ⟩ := (realize_doubleJumpAssignmentFormula v).mp h
  obtain ⟨E,hz,hs,ha,hm,B,c,C,hBC,rho,hp,hrho,hagree⟩ :=
    extendableAssignmentFormula_constructs_persistentExtension w hExt
  let d := w ∘ extendableDomain
  let s := w ∘ extendableSuccessor
  let a := w ∘ extendableAddition
  let m := w ∘ extendableMultiplication
  let z := w extendableZero
  let b := w ∘ Sum.inr
  have hTyped := (bundledAssignmentFormula_context extendableDomain extendableSuccessor
    extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mp
      (Formula.realize_inf.mp (Formula.realize_inf.mp hExt).2).1
  obtain ⟨x,hx⟩ := B.real_of_graph s a m z hTyped (name 0) (v 0) hG₀
  obtain ⟨y,hy⟩ := B.real_of_graph s a m z hTyped (name 1) (v 1) hG₁
  have hname : name = ![(E x.val).val,(E y.val).val] := by
    funext i
    fin_cases i
    · exact hx
    · exact hy
  rw [hname] at hDJ
  let := natMembershipStructure (assignmentRelation d E b)
  have hxy := (realize_modelDegreeDoubleJumpFormula (assignmentRelation d E b)
    (fun _ => Iff.rfl) B.theory B.standard B.extensional B.arithmetic
    d (assignmentBinary b 0) E (fun _ _ => Iff.rfl) x.val y.val).mp hDJ
  have hxB : AbstractDegree.nativeDegree (assignmentRelation d E b) B.numeral x ∈ B.native := by
    change _ ∈ (B.native : Set ClassicalDegree)
    rw [B.native_coe]
    exact ⟨x,rfl⟩
  have hyB : AbstractDegree.nativeDegree (assignmentRelation d E b) B.numeral y ∈ B.native := by
    change _ ∈ (B.native : Set ClassicalDegree)
    rw [B.native_coe]
    exact ⟨y,rfl⟩
  let xB : B.native := ⟨_,hxB⟩
  let yB : B.native := ⟨_,hyB⟩
  refine ⟨C.native,C.native_countable,C.native_jump,rho,hp,
    ⟨xB.val,hBC hxB⟩,⟨yB.val,hBC hyB⟩,hxy,?_,?_⟩
  · exact (hagree xB).trans ((B.graph x hxB _).mp (hx ▸ hG₀))
  · exact (hagree yB).trans ((B.graph y hyB _).mp (hy ▸ hG₁))

end TuringJump.OrderLanguage
