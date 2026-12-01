module

public import TuringJump.Models.SetForcing.Atomic
public import TuringJump.Models.Cohen.AtomicClauseFormula

/-! Actual set-coded order and atomic predicate interpretation for arbitrary
original set-coded preorders, reusing the existing literal clause syntax. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def forcingOrderTable : ZFSet :=
  ZFSet.sep (fun z => ∃ p q : CodedCondition P,
    z = ZFSet.pair p.val q.val ∧ p ≤ q) (ZFSet.prod P P)

theorem pair_mem_forcingOrderTable (p q : CodedCondition P) :
    ZFSet.pair p.val q.val ∈ (forcingOrderTable (P := P)) ↔ p ≤ q := by
  rw [forcingOrderTable, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, r, s, he, hrs⟩
    obtain ⟨hr, hs⟩ := ZFSet.pair_inj.mp he
    have hr' : r = p := CodedCondition.ext hr.symm
    have hs' : s = q := CodedCondition.ext hs.symm
    simpa only [hr', hs'] using hrs
  · intro hpq
    exact ⟨ZFSet.mem_prod.mpr ⟨p.val,p.mem,q.val,q.mem,rfl⟩,p,q,rfl,hpq⟩

noncomputable def atomicClausePredicates : ℕ → ZFSet → ZFSet → ZFSet → Prop
  | 0, p, sigma, tau => ∃ h : p ∈ P, ForcesEq ⟨p, h⟩ sigma tau
  | 1, p, sigma, tau => ∃ h : p ∈ P, ForcesMem ⟨p, h⟩ sigma tau
  | _ + 2, _, _, _ => False

/-- Parameters are the original condition, arbitrary original names, and the
original condition and order sets. -/
noncomputable def atomicClauseAssignment (p : CodedCondition P) (sigma tau : ZFSet) :
    Fin 5 → SetUniverse :=
  ![⟨p.val⟩, ⟨sigma⟩, ⟨tau⟩, ⟨P⟩, ⟨(forcingOrderTable (P := P))⟩]

/-- Exact satisfaction for every original condition and every pair of ZF sets.
The binary functions are arbitrary and unused. -/
theorem atomicMemClause_actual (f : ℕ → ZFSet → ZFSet → ZFSet)
    (p : CodedCondition P) (sigma tau : ZFSet) :
    letI := membershipExpansionStructure (atomicClausePredicates (P := P)) f
    CodedCohen.atomicMemClause.Realize Empty.elim (atomicClauseAssignment p sigma tau) ↔
      ForcesMem p sigma tau := by
  let := membershipExpansionStructure (atomicClausePredicates (P := P)) f
  rw [CodedCohen.atomicMemClause_realize (atomicClausePredicates (P := P)) f, forcesMem_iff]
  change (∀ q : SetUniverse, q.value ∈ P →
    ZFSet.pair q.value p.val ∈ (forcingOrderTable (P := P)) →
    ∃ s : SetUniverse, s.value ∈ P ∧
      ZFSet.pair s.value q.value ∈ (forcingOrderTable (P := P)) ∧
      ∃ rho r : SetUniverse, r.value ∈ P ∧
        ZFSet.pair rho.value r.value ∈ tau ∧
        ZFSet.pair s.value r.value ∈ (forcingOrderTable (P := P)) ∧
        (atomicClausePredicates (P := P)) 0 s.value sigma rho.value) ↔ _
  constructor
  · intro h q hq
    obtain ⟨s, hs, hsq, rho, r, hr, hpair, hsr, heq⟩ :=
      h ⟨q.val⟩ q.mem ((pair_mem_forcingOrderTable q p).mpr hq)
    obtain ⟨_, heq⟩ := heq
    exact ⟨⟨s.value, hs⟩,
      (pair_mem_forcingOrderTable ⟨s.value, hs⟩ q).mp hsq,
      rho.value, ⟨r.value, hr⟩, hpair,
      (pair_mem_forcingOrderTable ⟨s.value, hs⟩ ⟨r.value, hr⟩).mp hsr, heq⟩
  · intro h q hq hqp
    let q' : CodedCondition P := ⟨q.value, hq⟩
    obtain ⟨s, hsq, rho, r, hpair, hsr, heq⟩ :=
      h q' ((pair_mem_forcingOrderTable q' p).mp hqp)
    exact ⟨⟨s.val⟩, s.mem, (pair_mem_forcingOrderTable s q').mpr hsq,
      ⟨rho⟩, ⟨r.val⟩, r.mem, hpair,
      (pair_mem_forcingOrderTable s r).mpr hsr, s.mem, heq⟩

private theorem guardedEqSide_iff (p : CodedCondition P) (sigma tau : ZFSet) :
    (∀ rho r : SetUniverse, r.value ∈ P →
      ZFSet.pair rho.value r.value ∈ sigma →
      ∀ q : SetUniverse, q.value ∈ P →
        ZFSet.pair q.value p.val ∈ (forcingOrderTable (P := P)) →
        ZFSet.pair q.value r.value ∈ (forcingOrderTable (P := P)) →
        (atomicClausePredicates (P := P)) 1 q.value rho.value tau) ↔
      ∀ rho, ∀ r : CodedCondition P, ZFSet.pair rho r.val ∈ sigma →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q rho tau := by
  constructor
  · intro h rho r hpair q hqp hqr
    obtain ⟨_, hm⟩ := h ⟨rho⟩ ⟨r.val⟩ r.mem hpair ⟨q.val⟩ q.mem
      ((pair_mem_forcingOrderTable q p).mpr hqp)
      ((pair_mem_forcingOrderTable q r).mpr hqr)
    exact hm
  · intro h rho r hr hpair q hq hqp hqr
    let q' : CodedCondition P := ⟨q.value, hq⟩
    let r' : CodedCondition P := ⟨r.value, hr⟩
    exact ⟨hq, h rho.value r' hpair q'
      ((pair_mem_forcingOrderTable q' p).mp hqp)
      ((pair_mem_forcingOrderTable q' r').mp hqr)⟩

/-- Exact two-sided equality satisfaction, with no correctness assumption. -/
theorem atomicEqClause_actual (f : ℕ → ZFSet → ZFSet → ZFSet)
    (p : CodedCondition P) (sigma tau : ZFSet) :
    letI := membershipExpansionStructure (atomicClausePredicates (P := P)) f
    CodedCohen.atomicEqClause.Realize Empty.elim (atomicClauseAssignment p sigma tau) ↔
      ForcesEq p sigma tau := by
  let := membershipExpansionStructure (atomicClausePredicates (P := P)) f
  rw [CodedCohen.atomicEqClause, BoundedFormula.realize_inf,
    CodedCohen.atomicEqSide_realize (atomicClausePredicates (P := P)) f,
    CodedCohen.atomicEqSide_realize (atomicClausePredicates (P := P)) f, forcesEq_iff]
  exact and_congr (guardedEqSide_iff p sigma tau) (guardedEqSide_iff p tau sigma)


end TuringJump.Models.SetForcing
