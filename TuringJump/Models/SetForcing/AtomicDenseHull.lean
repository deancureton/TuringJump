module

public import TuringJump.Models.SetForcing.ExpandedCollapse
public import TuringJump.Models.SetForcing.AtomicDense
public import TuringJump.Models.Cohen.AtomicDenseHull

/-! Exact active-entry witness retention for arbitrary original set-coded
preorders in richer expanded elementary hulls. The shared finite formulas are
pure syntax; their interpretation here uses the original arbitrary poset. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Semantic tail used only to state the exact interpretation of the literal
formula; it adds no assumptions about forcing. -/
def denseWitnessProperty (positive : Bool) (p : CodedCondition P)
    (sigma tau rho : ZFSet) : Prop :=
  if positive then ForcesEq p sigma rho else NoForcesMem p rho tau

private theorem guarded_denseWitness_iff {A : Type*} (value : A → ZFSet)
    (cover : ∀ p : CodedCondition P, ∃ a, value a = p.val)
    (positive : Bool) (p : CodedCondition P) (sigma tau : ZFSet) :
    (∃ rho r : A, value r ∈ P ∧
      ZFSet.pair (value rho) (value r) ∈ (if positive then tau else sigma) ∧
      ZFSet.pair p.val (value r) ∈ (forcingOrderTable (P := P)) ∧
      (if positive then (atomicClausePredicates (P := P)) 0 p.val sigma (value rho) else
        ∀ q : A, value q ∈ P →
          ZFSet.pair (value q) p.val ∈ (forcingOrderTable (P := P)) →
          ¬ (atomicClausePredicates (P := P)) 1 (value q) (value rho) tau)) ↔
    ∃ rho : A, ∃ r : CodedCondition P,
      ZFSet.pair (value rho) r.val ∈ (if positive then tau else sigma) ∧
      p ≤ r ∧ denseWitnessProperty positive p sigma tau (value rho) := by
  have tail (rho : A) :
      (if positive then (atomicClausePredicates (P := P)) 0 p.val sigma (value rho) else
        ∀ q : A, value q ∈ P →
          ZFSet.pair (value q) p.val ∈ (forcingOrderTable (P := P)) →
          ¬ (atomicClausePredicates (P := P)) 1 (value q) (value rho) tau) ↔
      denseWitnessProperty positive p sigma tau (value rho) := by
    cases positive with
    | true =>
      change (∃ h : p.val ∈ P, ForcesEq ⟨p.val, h⟩ sigma (value rho)) ↔ _
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨p.mem, h⟩⟩
    | false =>
      change (∀ q : A, value q ∈ P →
        ZFSet.pair (value q) p.val ∈ (forcingOrderTable (P := P)) →
        ¬ (∃ h : value q ∈ P, ForcesMem ⟨value q, h⟩ (value rho) tau)) ↔
          NoForcesMem p (value rho) tau
      rw [noForcesMem_iff]
      constructor
      · intro h q hqp hm
        obtain ⟨a, ha⟩ := cover q
        have hc : value a ∈ P := ha ▸ q.mem
        apply h a hc
        · simpa only [ha] using (pair_mem_forcingOrderTable q p).mpr hqp
        · exact ⟨hc, by simpa only [ha] using hm⟩
      · intro h q hq hqp hm
        obtain ⟨_, hm⟩ := hm
        exact h ⟨value q, hq⟩
          ((pair_mem_forcingOrderTable ⟨value q, hq⟩ p).mp hqp) hm
  constructor
  · rintro ⟨rho, r, hr, hpair, hpr, ht⟩
    exact ⟨rho, ⟨value r, hr⟩, hpair,
      (pair_mem_forcingOrderTable p ⟨value r, hr⟩).mp hpr, (tail rho).mp ht⟩
  · rintro ⟨rho, r, hpair, hpr, ht⟩
    obtain ⟨a, ha⟩ := cover r
    refine ⟨rho, a, ha ▸ r.mem, ?_, ?_, (tail rho).mpr ht⟩
    · simpa only [ha] using hpair
    · simpa only [ha] using (pair_mem_forcingOrderTable p r).mpr hpr

/-- The same witness retention in an arbitrary richer actual expansion. -/
theorem expansion_hull_denseWitness_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (positive : Bool) (p : CodedCondition P)
      (sigma tau : expandedMembershipReduct T),
    (∃ rho, ∃ r : CodedCondition P,
      ZFSet.pair rho r.val ∈ (if positive then tau.val.value else sigma.val.value) ∧
      p ≤ r ∧ denseWitnessProperty positive p sigma.val.value tau.val.value rho) ↔
    ∃ rho : expandedMembershipReduct T, ∃ r : CodedCondition P,
      ZFSet.pair rho.val.value r.val ∈
        (if positive then tau.val.value else sigma.val.value) ∧
      p ≤ r ∧ denseWitnessProperty positive p sigma.val.value tau.val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T hP hO hcond positive p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val⟩, hcond p⟩, sigma, tau, ⟨⟨P⟩, hP⟩,
      ⟨⟨(forcingOrderTable (P := P))⟩, hO⟩]
  have hv : (fun i => (v i).val) =
      atomicClauseAssignment p sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> rfl
  have ht : (CodedCohen.denseWitnessFormula positive).Realize (fun i => (v i).val) ↔
      (CodedCohen.denseWitnessFormula positive).Realize v :=
    expandedMembershipReduct_map_formula T (CodedCohen.denseWitnessFormula positive) v
  have hamb : (CodedCohen.denseWitnessFormula positive).Realize
      (atomicClauseAssignment p sigma.val.value tau.val.value) ↔
      ∃ rho, ∃ r : CodedCondition P,
        ZFSet.pair rho r.val ∈ (if positive then tau.val.value else sigma.val.value) ∧
        p ≤ r ∧ denseWitnessProperty positive p sigma.val.value tau.val.value rho := by
    rw [CodedCohen.denseWitnessFormula_realize,CodedCohen.denseWitnessClause_realize R f]
    simp only [h0,h1]
    change (∃ rho r : SetUniverse, r.value ∈ P ∧
      ZFSet.pair rho.value r.value ∈ (if positive then tau.val.value else sigma.val.value) ∧
      ZFSet.pair p.val r.value ∈ (forcingOrderTable (P := P)) ∧
      (if positive then (atomicClausePredicates (P := P)) 0 p.val sigma.val.value rho.value else
        ∀ q : SetUniverse, q.value ∈ P →
          ZFSet.pair q.value p.val ∈ (forcingOrderTable (P := P)) →
          ¬ (atomicClausePredicates (P := P)) 1 q.value rho.value tau.val.value)) ↔ _
    rw [guarded_denseWitness_iff SetUniverse.value (fun p => ⟨⟨p.val⟩,rfl⟩)]
    exact ⟨fun ⟨rho,h⟩ => ⟨rho.value,h⟩,fun ⟨rho,h⟩ => ⟨⟨rho⟩,h⟩⟩
  rw [hv, hamb, CodedCohen.denseWitnessFormula_realize,
    CodedCohen.hull_denseWitnessClause_realize R f positive T] at ht
  simp only [h0,h1] at ht
  rw [ht]
  exact guarded_denseWitness_iff (fun x : expandedMembershipReduct T => x.val.value)
    (fun p => ⟨⟨⟨p.val⟩, hcond p⟩, rfl⟩) positive p sigma.val.value tau.val.value


theorem expansion_hull_memWitness_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (q : CodedCondition P) (sigma tau : expandedMembershipReduct T),
    MemWitness sigma.val.value tau.val.value q ↔
      ∃ rho : expandedMembershipReduct T, ∃ r : CodedCondition P,
        ZFSet.pair rho.val.value r.val ∈ tau.val.value ∧ q ≤ r ∧
        ForcesEq q sigma.val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T hP hO hcond q sigma tau
  rw [memWitness_iff]
  exact expansion_hull_denseWitness_iff R f h0 h1 T hP hO hcond true q sigma tau

/-- Exact equality-decision alternatives on hull names, retaining actual
permanent nonmembership over every original condition in each negative branch. -/
theorem expansion_hull_eqDecisionPred_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hP : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcond : ∀ p : CodedCondition P,
        SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (p : CodedCondition P) (sigma tau : expandedMembershipReduct T),
    EqDecisionPred sigma.val.value tau.val.value p ↔
      ForcesEq p sigma.val.value tau.val.value ∨
      (∃ rho : expandedMembershipReduct T, ∃ r : CodedCondition P,
        ZFSet.pair rho.val.value r.val ∈ sigma.val.value ∧ p ≤ r ∧
        NoForcesMem p rho.val.value tau.val.value) ∨
      (∃ rho : expandedMembershipReduct T, ∃ r : CodedCondition P,
        ZFSet.pair rho.val.value r.val ∈ tau.val.value ∧ p ≤ r ∧
        NoForcesMem p rho.val.value sigma.val.value) := by
  let := membershipExpansionStructure R f
  intro T hP hO hcond p sigma tau
  rw [eqDecisionPred_iff]
  exact or_congr Iff.rfl (or_congr
    (expansion_hull_denseWitness_iff R f h0 h1 T hP hO hcond false p sigma tau)
    (expansion_hull_denseWitness_iff R f h0 h1 T hP hO hcond false p tau sigma))

end TuringJump.Models.SetForcing
