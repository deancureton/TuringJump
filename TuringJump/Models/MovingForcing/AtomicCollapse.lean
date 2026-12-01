module

public import TuringJump.Models.MovingForcing.AtomicClauses

/-! Actual atomic forcing preservation when the original poset moves through
collapse. Every native condition is the image of exactly an original hull
condition. Restricted recursion is derived from the same richer expansion. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

/-- Both original ambient atomic predicates equal their actual native
counterparts on the moved poset, without retaining off-hull conditions. -/
theorem expansion_atomicForcing_moving_collapse
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p sigma tau, R 0 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 0 p sigma tau)
      (_h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P.val.value) 1 p sigma tau)
      (sigma tau : expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P.val.value),
      letI := movingConditionPreorder e P
      (ForcesMem p.val sigma.val.value tau.val.value ↔
        ForcesMem (movingConditionEquiv e P p) (collapseElement e sigma) (collapseElement e tau)) ∧
      (ForcesEq p.val sigma.val.value tau.val.value ↔
        ForcesEq (movingConditionEquiv e P p) (collapseElement e sigma) (collapseElement e tau)) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1
  let := movingConditionPreorder e P
  let S := expandedMembershipReduct T
  let L := movingConditionOrderIso e P
  have hPS : SetUniverse.mk P.val.value ∈ S := P.property
  have hOS : SetUniverse.mk (forcingOrderTable (P := P.val.value)) ∈ S := hO ▸ O.property
  have hMem (sigma tau : S) (p : HullCondition S P.val.value) :=
    expansion_hull_forcesMem_moving_iff R f h0 T hPS hOS p sigma tau
  have hEq (sigma tau : S) (p : HullCondition S P.val.value) :=
    expansion_hull_forcesEq_moving_iff R f h1 T hPS hOS p sigma tau
  have hall : ∀ a b, ∀ sigma tau : S, sigma.val.value = a → tau.val.value = b →
      ∀ p : HullCondition S P.val.value,
      (ForcesMem p.val a b ↔ ForcesMem (L p) (collapseElement e sigma) (collapseElement e tau)) ∧
      (ForcesEq p.val a b ↔ ForcesEq (L p) (collapseElement e sigma) (collapseElement e tau)) := by
    intro a b
    apply CodedCohen.namePair_induction
      (fun a b => ∀ sigma tau : S, sigma.val.value = a → tau.val.value = b →
        ∀ p : HullCondition S P.val.value,
        (ForcesMem p.val a b ↔ ForcesMem (L p) (collapseElement e sigma) (collapseElement e tau)) ∧
        (ForcesEq p.val a b ↔ ForcesEq (L p) (collapseElement e sigma) (collapseElement e tau)))
    intro a b ihA ihB sigma tau ha hb p
    subst a b
    constructor
    · rw [hMem,forcesMem_iff]
      constructor
      · intro h q hq
        have hq' : L.symm q ≤ p := by simpa using L.symm.monotone hq
        obtain ⟨s,hs,rho,r,he,hr,hforce⟩ := h (L.symm q) hq'
        refine ⟨L s,by simpa using L.monotone hs,collapseElement e rho,L r,?_,L.monotone hr,?_⟩
        · exact (pair_movingCondition_mem_collapseElement_iff e P rho tau r).mpr he
        · exact ((ihB rho.val.value ⟨r.val.val,he⟩).1 sigma rho rfl rfl s).2.mp hforce
      · intro h q hq
        obtain ⟨s,hs,x,r,he,hr,hforce⟩ := h (L q) (L.monotone hq)
        obtain ⟨rho,hrho,he'⟩ := pair_movingCondition_mem_collapseElement_lift e P tau r he
        refine ⟨L.symm s,by simpa using L.symm.monotone hs,
          rho,L.symm r,he',L.symm.monotone hr,?_⟩
        apply ((ihB rho.val.value ⟨(L.symm r).val.val,he'⟩).1 sigma rho rfl rfl (L.symm s)).2.mpr
        simpa only [OrderIso.apply_symm_apply,hrho] using hforce
    · rw [hEq,forcesEq_iff]
      apply and_congr
      · constructor
        · intro h x r he q hqp hqr
          obtain ⟨rho,hrho,he'⟩ := pair_movingCondition_mem_collapseElement_lift e P sigma r he
          have hq' : L.symm q ≤ p := by simpa using L.symm.monotone hqp
          have hf := ((ihA rho.val.value ⟨(L.symm r).val.val,he'⟩).1 rho tau rfl rfl (L.symm q)).1.mp
            (h rho (L.symm r) he' (L.symm q) hq' (L.symm.monotone hqr))
          simpa only [OrderIso.apply_symm_apply,hrho] using hf
        · intro h rho r he q hqp hqr
          apply ((ihA rho.val.value ⟨r.val.val,he⟩).1 rho tau rfl rfl q).1.mpr
          exact h (collapseElement e rho) (L r)
            ((pair_movingCondition_mem_collapseElement_iff e P rho sigma r).mpr he)
            (L q) (L.monotone hqp) (L.monotone hqr)
      · constructor
        · intro h x r he q hqp hqr
          obtain ⟨rho,hrho,he'⟩ := pair_movingCondition_mem_collapseElement_lift e P tau r he
          have hq' : L.symm q ≤ p := by simpa using L.symm.monotone hqp
          have hf := ((ihB rho.val.value ⟨(L.symm r).val.val,he'⟩).2 rho sigma rfl rfl (L.symm q)).1.mp
            (h rho (L.symm r) he' (L.symm q) hq' (L.symm.monotone hqr))
          simpa only [OrderIso.apply_symm_apply,hrho] using hf
        · intro h rho r he q hqp hqr
          apply ((ihB rho.val.value ⟨r.val.val,he⟩).2 rho sigma rfl rfl q).1.mpr
          exact h (collapseElement e rho) (L r)
            ((pair_movingCondition_mem_collapseElement_iff e P rho tau r).mpr he)
            (L q) (L.monotone hqp) (L.monotone hqr)
  intro sigma tau p
  exact hall sigma.val.value tau.val.value sigma tau rfl rfl p

end TuringJump.Models.SetForcing
