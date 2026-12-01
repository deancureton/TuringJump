module

public import TuringJump.Models.SetForcing.ClauseFormula
public import TuringJump.Models.Cohen.AtomicHullClauses

/-! Preservation of actual atomic forcing in arbitrary richer predicate expansions.
Only symbols 0 and 1 are fixed; all other predicates and all functions remain
those of the supplied expansion throughout elementarity and collapse. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

variable (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)

/-- Ambient membership-clause satisfaction uses only predicate symbol zero. -/
theorem expansion_atomicMemFormula_actual
    (h0 : ∀ p sigma tau, R 0 p sigma tau ↔ (atomicClausePredicates (P := P)) 0 p sigma tau)
    (p : CodedCondition P) (sigma tau : ZFSet) :
    letI := membershipExpansionStructure R f
    CodedCohen.atomicMemFormula.Realize (atomicClauseAssignment p sigma tau) ↔ ForcesMem p sigma tau := by
  let := membershipExpansionStructure R f
  rw [CodedCohen.atomicMemFormula_realize, CodedCohen.atomicMemClause_realize R f]
  simp_rw [h0]
  exact (CodedCohen.atomicMemClause_realize (atomicClausePredicates (P := P)) f _).symm.trans
    (atomicMemClause_actual f p sigma tau)

/-- Ambient equality-clause satisfaction uses only predicate symbol one. -/
theorem expansion_atomicEqFormula_actual
    (h1 : ∀ p sigma tau, R 1 p sigma tau ↔ (atomicClausePredicates (P := P)) 1 p sigma tau)
    (p : CodedCondition P) (sigma tau : ZFSet) :
    letI := membershipExpansionStructure R f
    CodedCohen.atomicEqFormula.Realize (atomicClauseAssignment p sigma tau) ↔ ForcesEq p sigma tau := by
  let := membershipExpansionStructure R f
  rw [CodedCohen.atomicEqFormula_realize, CodedCohen.atomicEqClause, BoundedFormula.realize_inf,
    CodedCohen.atomicEqSide_realize R f, CodedCohen.atomicEqSide_realize R f]
  simp_rw [h1]
  exact (by
    let := membershipExpansionStructure (atomicClausePredicates (P := P)) f
    have h := atomicEqClause_actual f p sigma tau
    rw [CodedCohen.atomicEqClause, BoundedFormula.realize_inf,
      CodedCohen.atomicEqSide_realize (atomicClausePredicates (P := P)) f,
      CodedCohen.atomicEqSide_realize (atomicClausePredicates (P := P)) f] at h
    exact h)

/-- Membership forcing on actual hull names has the exact dense-witness
clause with a hull name witness. All original conditions remain quantified. -/
theorem expansion_hull_forcesMem_iff
    (h0 : ∀ p sigma tau, R 0 p sigma tau ↔ (atomicClausePredicates (P := P)) 0 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (p : CodedCondition P) (sigma tau : expandedMembershipReduct T),
      ForcesMem p sigma.val.value tau.val.value ↔
        ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ rho : expandedMembershipReduct T,
          ∃ r : CodedCondition P,
            ZFSet.pair rho.val.value r.val ∈ tau.val.value ∧ s ≤ r ∧
              ForcesEq s sigma.val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T hP hO hcond p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val⟩, hcond p⟩, sigma, tau, ⟨⟨P⟩, hP⟩,
      ⟨⟨(forcingOrderTable (P := P))⟩, hO⟩]
  have hv : (fun i => (v i).val) =
      atomicClauseAssignment p sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> rfl
  have ht : CodedCohen.atomicMemFormula.Realize (fun i => (v i).val) ↔
      CodedCohen.atomicMemFormula.Realize v :=
    expandedMembershipReduct_map_formula T CodedCohen.atomicMemFormula v
  rw [hv, expansion_atomicMemFormula_actual R f h0, CodedCohen.atomicMemFormula_realize] at ht
  rw [ht, CodedCohen.hull_atomicMemClause_realize R f T]
  simp_rw [h0]
  change (∀ q : expandedMembershipReduct T, q.val.value ∈ P →
    ZFSet.pair q.val.value p.val ∈ (forcingOrderTable (P := P)) →
    ∃ s : expandedMembershipReduct T, s.val.value ∈ P ∧
      ZFSet.pair s.val.value q.val.value ∈ (forcingOrderTable (P := P)) ∧
      ∃ rho r : expandedMembershipReduct T, r.val.value ∈ P ∧
        ZFSet.pair rho.val.value r.val.value ∈ tau.val.value ∧
        ZFSet.pair s.val.value r.val.value ∈ (forcingOrderTable (P := P)) ∧
        (atomicClausePredicates (P := P)) 0 s.val.value sigma.val.value rho.val.value) ↔ _
  constructor
  · intro h q hq
    obtain ⟨s, hs, hsq, rho, r, hr, hpair, hsr, heq⟩ :=
      h ⟨⟨q.val⟩, hcond q⟩ q.mem ((pair_mem_forcingOrderTable q p).mpr hq)
    obtain ⟨_, heq⟩ := heq
    exact ⟨⟨s.val.value, hs⟩,
      (pair_mem_forcingOrderTable ⟨s.val.value, hs⟩ q).mp hsq,
      rho, ⟨r.val.value, hr⟩, hpair,
      (pair_mem_forcingOrderTable ⟨s.val.value, hs⟩ ⟨r.val.value, hr⟩).mp hsr, heq⟩
  · intro h q hq hqp
    let q' : CodedCondition P := ⟨q.val.value, hq⟩
    obtain ⟨s, hsq, rho, r, hpair, hsr, heq⟩ :=
      h q' ((pair_mem_forcingOrderTable q' p).mp hqp)
    exact ⟨⟨⟨s.val⟩, hcond s⟩, s.mem, (pair_mem_forcingOrderTable s q').mpr hsq,
      rho, ⟨⟨r.val⟩, hcond r⟩, r.mem, hpair,
      (pair_mem_forcingOrderTable s r).mpr hsr, s.mem, heq⟩

private theorem expansion_hull_guardedEqSide_iff :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (p : CodedCondition P) (sigma tau : expandedMembershipReduct T),
      (∀ rho r : expandedMembershipReduct T, r.val.value ∈ P →
        ZFSet.pair rho.val.value r.val.value ∈ sigma.val.value →
        ∀ q : expandedMembershipReduct T, q.val.value ∈ P →
          ZFSet.pair q.val.value p.val ∈ (forcingOrderTable (P := P)) →
          ZFSet.pair q.val.value r.val.value ∈ (forcingOrderTable (P := P)) →
          (atomicClausePredicates (P := P)) 1 q.val.value rho.val.value tau.val.value) ↔
      ∀ rho : expandedMembershipReduct T, ∀ r : CodedCondition P,
        ZFSet.pair rho.val.value r.val ∈ sigma.val.value →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q rho.val.value tau.val.value := by
  let := membershipExpansionStructure R f
  intro T hcond p sigma tau
  constructor
  · intro h rho r hpair q hqp hqr
    obtain ⟨_, hm⟩ := h rho ⟨⟨r.val⟩, hcond r⟩ r.mem hpair
      ⟨⟨q.val⟩, hcond q⟩ q.mem
      ((pair_mem_forcingOrderTable q p).mpr hqp)
      ((pair_mem_forcingOrderTable q r).mpr hqr)
    exact hm
  · intro h rho r hr hpair q hq hqp hqr
    let q' : CodedCondition P := ⟨q.val.value, hq⟩
    let r' : CodedCondition P := ⟨r.val.value, hr⟩
    exact ⟨hq, h rho r' hpair q'
      ((pair_mem_forcingOrderTable q' p).mp hqp)
      ((pair_mem_forcingOrderTable q' r').mp hqr)⟩

/-- Equality forcing on actual hull names retains both recursive clauses,
with hull names and all original conditions. The reverse implication uses
expanded elementarity of the entire literal clause. -/
theorem expansion_hull_forcesEq_iff
    (h1 : ∀ p sigma tau, R 1 p sigma tau ↔ (atomicClausePredicates (P := P)) 1 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (p : CodedCondition P) (sigma tau : expandedMembershipReduct T),
      ForcesEq p sigma.val.value tau.val.value ↔
        (∀ rho : expandedMembershipReduct T, ∀ r : CodedCondition P,
          ZFSet.pair rho.val.value r.val ∈ sigma.val.value →
          ∀ q, q ≤ p → q ≤ r → ForcesMem q rho.val.value tau.val.value) ∧
        (∀ rho : expandedMembershipReduct T, ∀ r : CodedCondition P,
          ZFSet.pair rho.val.value r.val ∈ tau.val.value →
          ∀ q, q ≤ p → q ≤ r → ForcesMem q rho.val.value sigma.val.value) := by
  let := membershipExpansionStructure R f
  intro T hP hO hcond p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val⟩, hcond p⟩, sigma, tau, ⟨⟨P⟩, hP⟩,
      ⟨⟨(forcingOrderTable (P := P))⟩, hO⟩]
  have hv : (fun i => (v i).val) =
      atomicClauseAssignment p sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> rfl
  have ht : CodedCohen.atomicEqFormula.Realize (fun i => (v i).val) ↔
      CodedCohen.atomicEqFormula.Realize v :=
    expandedMembershipReduct_map_formula T CodedCohen.atomicEqFormula v
  rw [hv, expansion_atomicEqFormula_actual R f h1, CodedCohen.atomicEqFormula_realize] at ht
  rw [ht, CodedCohen.atomicEqClause, BoundedFormula.realize_inf,
    CodedCohen.hull_atomicEqSide_realize R f,
    CodedCohen.hull_atomicEqSide_realize R f]
  simp_rw [h1]
  exact and_congr (expansion_hull_guardedEqSide_iff R f T hcond p sigma tau)
    (expansion_hull_guardedEqSide_iff R f T hcond p tau sigma)


end TuringJump.Models.SetForcing
