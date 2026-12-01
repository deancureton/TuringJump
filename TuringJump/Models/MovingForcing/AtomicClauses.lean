module

public import TuringJump.Models.SetForcing.AtomicHullClauses
public import TuringJump.Models.Collapse.MovingConditions

/-! Actual atomic forcing clauses on original conditions retained in the hull.
Only the poset and its order table are retained; arbitrary original conditions
may move or be absent. The same richer expansion supplies every clause. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]
variable (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)

/-- Dense membership witnesses quantify over precisely the original conditions
in the actual hull, with original name witnesses also in that hull. -/
theorem expansion_hull_forcesMem_moving_iff
    (h0 : ∀ p sigma tau, R 0 p sigma tau ↔ atomicClausePredicates (P := P) 0 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P)
      (sigma tau : expandedMembershipReduct T),
      ForcesMem p.val sigma.val.value tau.val.value ↔
        ∀ q : HullCondition (expandedMembershipReduct T) P, q ≤ p →
          ∃ s : HullCondition (expandedMembershipReduct T) P, s ≤ q ∧
            ∃ rho : expandedMembershipReduct T,
              ∃ r : HullCondition (expandedMembershipReduct T) P,
                ZFSet.pair rho.val.value r.val.val ∈ tau.val.value ∧ s ≤ r ∧
                  ForcesEq s.val sigma.val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T hP hO p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val.val⟩,p.property⟩,sigma,tau,⟨⟨P⟩,hP⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hO⟩]
  have hv : (fun i => (v i).val) = atomicClauseAssignment p.val sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> rfl
  have ht : CodedCohen.atomicMemFormula.Realize (fun i => (v i).val) ↔
      CodedCohen.atomicMemFormula.Realize v :=
    expandedMembershipReduct_map_formula T CodedCohen.atomicMemFormula v
  rw [hv,expansion_atomicMemFormula_actual R f h0,CodedCohen.atomicMemFormula_realize] at ht
  rw [ht,CodedCohen.hull_atomicMemClause_realize R f T]
  simp_rw [h0]
  change (∀ q : expandedMembershipReduct T, q.val.value ∈ P →
    ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) →
    ∃ s : expandedMembershipReduct T, s.val.value ∈ P ∧
      ZFSet.pair s.val.value q.val.value ∈ forcingOrderTable (P := P) ∧
      ∃ rho r : expandedMembershipReduct T, r.val.value ∈ P ∧
        ZFSet.pair rho.val.value r.val.value ∈ tau.val.value ∧
        ZFSet.pair s.val.value r.val.value ∈ forcingOrderTable (P := P) ∧
        atomicClausePredicates (P := P) 0 s.val.value sigma.val.value rho.val.value) ↔ _
  constructor
  · intro h q hq
    obtain ⟨s,hs,hsq,rho,r,hr,hpair,hsr,heq⟩ :=
      h ⟨⟨q.val.val⟩,q.property⟩ q.val.mem
        ((pair_mem_forcingOrderTable q.val p.val).mpr hq)
    obtain ⟨_,heq⟩ := heq
    exact ⟨⟨⟨s.val.value,hs⟩,s.property⟩,
      (pair_mem_forcingOrderTable ⟨s.val.value,hs⟩ q.val).mp hsq,
      rho,⟨⟨r.val.value,hr⟩,r.property⟩,hpair,
      (pair_mem_forcingOrderTable ⟨s.val.value,hs⟩ ⟨r.val.value,hr⟩).mp hsr,heq⟩
  · intro h q hq hqp
    let q' : HullCondition (expandedMembershipReduct T) P := ⟨⟨q.val.value,hq⟩,q.property⟩
    obtain ⟨s,hsq,rho,r,hpair,hsr,heq⟩ :=
      h q' ((pair_mem_forcingOrderTable q'.val p.val).mp hqp)
    exact ⟨⟨⟨s.val.val⟩,s.property⟩,s.val.mem,
      (pair_mem_forcingOrderTable s.val q'.val).mpr hsq,
      rho,⟨⟨r.val.val⟩,r.property⟩,r.val.mem,hpair,
      (pair_mem_forcingOrderTable s.val r.val).mpr hsr,s.val.mem,heq⟩

private theorem moving_hull_guardedEqSide_iff :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (p : HullCondition (expandedMembershipReduct T) P)
      (sigma tau : expandedMembershipReduct T),
      (∀ rho r : expandedMembershipReduct T, r.val.value ∈ P →
        ZFSet.pair rho.val.value r.val.value ∈ sigma.val.value →
        ∀ q : expandedMembershipReduct T, q.val.value ∈ P →
          ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) →
          ZFSet.pair q.val.value r.val.value ∈ forcingOrderTable (P := P) →
          atomicClausePredicates (P := P) 1 q.val.value rho.val.value tau.val.value) ↔
      ∀ rho : expandedMembershipReduct T,
        ∀ r : HullCondition (expandedMembershipReduct T) P,
          ZFSet.pair rho.val.value r.val.val ∈ sigma.val.value →
          ∀ q : HullCondition (expandedMembershipReduct T) P,
            q ≤ p → q ≤ r → ForcesMem q.val rho.val.value tau.val.value := by
  let := membershipExpansionStructure R f
  intro T p sigma tau
  constructor
  · intro h rho r hpair q hqp hqr
    obtain ⟨_,hm⟩ := h rho ⟨⟨r.val.val⟩,r.property⟩ r.val.mem hpair
      ⟨⟨q.val.val⟩,q.property⟩ q.val.mem
      ((pair_mem_forcingOrderTable q.val p.val).mpr hqp)
      ((pair_mem_forcingOrderTable q.val r.val).mpr hqr)
    exact hm
  · intro h rho r hr hpair q hq hqp hqr
    let q' : HullCondition (expandedMembershipReduct T) P := ⟨⟨q.val.value,hq⟩,q.property⟩
    let r' : HullCondition (expandedMembershipReduct T) P := ⟨⟨r.val.value,hr⟩,r.property⟩
    exact ⟨hq,h rho r' hpair q'
      ((pair_mem_forcingOrderTable q'.val p.val).mp hqp)
      ((pair_mem_forcingOrderTable q'.val r'.val).mp hqr)⟩

/-- Both equality clauses use only original hull conditions, derived from
actual expanded elementarity rather than an assumed restricted recursion. -/
theorem expansion_hull_forcesEq_moving_iff
    (h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P) 1 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (p : HullCondition (expandedMembershipReduct T) P)
      (sigma tau : expandedMembershipReduct T),
      ForcesEq p.val sigma.val.value tau.val.value ↔
        (∀ rho : expandedMembershipReduct T,
          ∀ r : HullCondition (expandedMembershipReduct T) P,
            ZFSet.pair rho.val.value r.val.val ∈ sigma.val.value →
            ∀ q : HullCondition (expandedMembershipReduct T) P,
              q ≤ p → q ≤ r → ForcesMem q.val rho.val.value tau.val.value) ∧
        (∀ rho : expandedMembershipReduct T,
          ∀ r : HullCondition (expandedMembershipReduct T) P,
            ZFSet.pair rho.val.value r.val.val ∈ tau.val.value →
            ∀ q : HullCondition (expandedMembershipReduct T) P,
              q ≤ p → q ≤ r → ForcesMem q.val rho.val.value sigma.val.value) := by
  let := membershipExpansionStructure R f
  intro T hP hO p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val.val⟩,p.property⟩,sigma,tau,⟨⟨P⟩,hP⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hO⟩]
  have hv : (fun i => (v i).val) = atomicClauseAssignment p.val sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> rfl
  have ht : CodedCohen.atomicEqFormula.Realize (fun i => (v i).val) ↔
      CodedCohen.atomicEqFormula.Realize v :=
    expandedMembershipReduct_map_formula T CodedCohen.atomicEqFormula v
  rw [hv,expansion_atomicEqFormula_actual R f h1,CodedCohen.atomicEqFormula_realize] at ht
  rw [ht,CodedCohen.atomicEqClause,BoundedFormula.realize_inf,
    CodedCohen.hull_atomicEqSide_realize R f,CodedCohen.hull_atomicEqSide_realize R f]
  simp_rw [h1]
  exact and_congr (moving_hull_guardedEqSide_iff R f T p sigma tau)
    (moving_hull_guardedEqSide_iff R f T p tau sigma)

end TuringJump.Models.SetForcing
