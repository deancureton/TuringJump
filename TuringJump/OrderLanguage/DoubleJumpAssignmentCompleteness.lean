module

public import TuringJump.OrderLanguage.DoubleJumpAssignmentFormula
public import TuringJump.OrderLanguage.GlobalExtendableAssignment

/-! Completeness of the fixed candidate on automorphism images of ambient double-jump pairs.
Soundness uses global transfer and is not asserted by the completeness theorem. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding Coding.MembershipSyntax ClassicalDegree

/-- The fixed candidate contains every actual automorphism image of an
ambient double-jump pair. No invariance theorem is used. -/
theorem doubleJumpAssignmentFormula_orbit_complete
    (pi : ClassicalDegree ≃o ClassicalDegree) (a : ClassicalDegree) :
    doubleJumpAssignmentFormula.Realize ![pi a,pi (jump (jump a))] := by
  obtain ⟨w,hOuter,hContains,E,hz,hs,ha,hm,hGlobal⟩ :=
    exists_global_extendableAssignmentFormula_parameters pi
      {a,jump (jump a)} (Set.to_countable _)
  let d := w ∘ extendableDomain
  let s := w ∘ extendableSuccessor
  let add := w ∘ extendableAddition
  let mul := w ∘ extendableMultiplication
  let z := w extendableZero
  let b := w ∘ Sum.inr
  have hTyped := (Formula.realize_inf.mp (Formula.realize_inf.mp hOuter).2).1
  have hTyped' := (bundledAssignmentFormula_context extendableDomain extendableSuccessor
    extendableAddition extendableMultiplication extendableZero Sum.inr w E hz hs ha hm).mp hTyped
  obtain ⟨B⟩ := exists_nativeAssignmentData d s add mul z E hz hs ha hm b hTyped'
  let r := assignmentRelation d E b
  let := natMembershipStructure r
  have hr : ∀ u : Fin 2 → ℕ,
      Structure.RelMap (L := membershipLanguage) orderRel.le u ↔ r (u 0) (u 1) :=
    fun _ => Iff.rfl
  obtain ⟨ω,z',f,_hStd,_hExt,hf,hI,hG⟩ := hGlobal
  have hnum : B.numeral = f := by
    funext n
    exact (B.numeral_graph n (f n)).mp ((hf n (f n)).mpr rfl)
  have hmem (x : ClassicalDegree) (hx : x ∈ ({a,jump (jump a)} : Set ClassicalDegree)) :
      x ∈ AbstractDegree.degreeImage r ω f := by
    have h := (hI (pi x)).mp (hContains x hx)
    obtain ⟨y,hy,heq⟩ := h
    exact (pi.injective heq) ▸ hy
  obtain ⟨x,hx⟩ := hmem a (by simp)
  obtain ⟨y,hy⟩ := hmem (jump (jump a)) (by simp)
  have hxd : ofSet (modelTrace r f x.val) = a := hx
  have hyd : ofSet (modelTrace r f y.val) = jump (jump a) := hy
  apply (realize_doubleJumpAssignmentFormula _).mpr
  refine ⟨w,![(E x.val).val,(E y.val).val],hOuter,?_,?_,?_⟩
  · apply (hG _ _).mpr
    exact ⟨x.val,x.property,rfl,by simpa using hxd.symm⟩
  · apply (hG _ _).mpr
    exact ⟨y.val,y.property,rfl,by simpa using hyd.symm⟩
  · apply (realize_modelDegreeDoubleJumpFormula r hr B.theory B.standard
      B.extensional B.arithmetic d (assignmentBinary b 0) E
      (fun _ _ => Iff.rfl) x.val y.val).mpr
    rw [hnum,hxd,hyd]

/-- Every actual ambient second-jump pair satisfies the fixed parameter-free
candidate. The identity global map suffices; no invariance theorem is used. -/
theorem doubleJumpAssignmentFormula_complete (a : ClassicalDegree) :
    doubleJumpAssignmentFormula.Realize ![a,jump (jump a)] := by
  simpa using doubleJumpAssignmentFormula_orbit_complete (OrderIso.refl _) a

end TuringJump.OrderLanguage
