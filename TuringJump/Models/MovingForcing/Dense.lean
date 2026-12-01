module

public import TuringJump.Models.Collapse.MovingConditions
public import TuringJump.Models.Cohen.AtomicHullClauses

/-! Original density moves through actual hull elementarity. The finite
witness formula uses only original membership and the actual order code. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

private def movingDenseWitnessClause : expandedMembershipLanguage.BoundedFormula Empty 4 :=
  (CodedCohen.clauseMem 4 1 ⊓ (CodedCohen.clauseMem 4 3 ⊓
    CodedCohen.clausePairMem 2 4 0)).ex

private def movingDenseWitnessFormula : expandedMembershipLanguage.Formula (Fin 4) :=
  movingDenseWitnessClause.toFormula.relabel (Sum.elim Empty.elim id)

private theorem movingDenseWitnessFormula_realize {X : Type*}
    [expandedMembershipLanguage.Structure X] (v : Fin 4 → X) :
    movingDenseWitnessFormula.Realize v ↔ movingDenseWitnessClause.Realize Empty.elim v := by
  simp only [movingDenseWitnessFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → X) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl


/-- An actual original dense code in the same expanded hull is dense in the
moved poset. Original off-hull witnesses are retained by literal elementarity. -/
theorem codedDense_collapse_moving
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O D : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = SetForcing.forcingOrderTable (P := P.val.value))
      (_hD : CodedDense P.val.value D.val.value),
      letI := movingConditionPreorder e P
      CodedDense (collapseElement e P) (collapseElement e D) := by
  let := membershipExpansionStructure R f
  intro T e P O D inst hO hD
  let := expandedMembershipReductStructure T
  let := movingConditionPreorder e P
  let L := movingConditionOrderIso e P
  intro p
  let p' := L.symm p
  let v : Fin 4 → expandedMembershipReduct T := ![hullConditionElement p',P,O,D]
  have ht : movingDenseWitnessFormula.Realize (fun i => (v i).val) ↔
      movingDenseWitnessFormula.Realize v :=
    expandedMembershipReduct_map_formula T movingDenseWitnessFormula v
  rw [movingDenseWitnessFormula_realize,movingDenseWitnessFormula_realize] at ht
  have hamb : movingDenseWitnessClause.Realize Empty.elim (fun i => (v i).val) := by
    obtain ⟨q,hqp,hqD⟩ := hD p'.val
    simp only [movingDenseWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.clauseMem_realize,CodedCohen.clausePairMem_realize]
    exact ⟨⟨q.val⟩,q.mem,hqD,hO ▸ (SetForcing.pair_mem_forcingOrderTable q p'.val).mpr hqp⟩
  have hres := ht.mp hamb
  simp only [movingDenseWitnessClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    CodedCohen.hull_clauseMem_realize,CodedCohen.hull_clausePairMem_realize] at hres
  change ∃ q : expandedMembershipReduct T, q.val.value ∈ P.val.value ∧
    q.val.value ∈ D.val.value ∧ ZFSet.pair q.val.value p'.val.val ∈ O.val.value at hres
  obtain ⟨Q,hQP,hQD,hQp⟩ := hres
  let q : HullCondition (expandedMembershipReduct T) P.val.value := ⟨⟨Q.val.value,hQP⟩,Q.property⟩
  have hqp : q ≤ p' := (SetForcing.pair_mem_forcingOrderTable q.val p'.val).mp (hO ▸ hQp)
  refine ⟨L q,?_,?_⟩
  · simpa only [p',OrderIso.apply_symm_apply] using L.monotone hqp
  · exact (collapseElement_mem_iff e Q D).mpr hQD

end TuringJump.Models
