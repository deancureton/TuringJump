module

public import TuringJump.Models.SetForcing.AtomicDenseHull
public import TuringJump.Models.MovingForcing.AtomicCollapse

/-! Finite atomic dense-witness clauses reflected in the same actual expanded
hull. Original ambient conditions outside the hull are never retained. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

private theorem ambient_guarded_denseWitness_iff {A : Type*} (value : A → ZFSet)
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

private def atomicNegativeClause : expandedMembershipLanguage.BoundedFormula Empty 5 :=
  ((CodedCohen.clauseMem 5 3).imp ((CodedCohen.clausePairMem 4 5 0).imp
    (CodedCohen.clauseRel 1 5 1 2).not)).all

private def atomicNegativeFormula : expandedMembershipLanguage.Formula (Fin 5) :=
  atomicNegativeClause.toFormula.relabel (Sum.elim Empty.elim id)

private theorem atomicNegativeFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (v : Fin 5 → A) :
    atomicNegativeFormula.Realize v ↔ atomicNegativeClause.Realize Empty.elim v := by
  simp only [atomicNegativeFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

/-- Permanent nonmembership over all original conditions is equivalent to its
restriction to conditions actually retained in the same elementary hull. -/
theorem expansion_hull_noForcesMem_restricted_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P) 1 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (P0 O : expandedMembershipReduct T) (_hP : P0.val.value = P)
      (_hO : O.val.value = forcingOrderTable (P := P))
      (p : CodedCondition P) (_hp : SetUniverse.mk p.val ∈ expandedMembershipReduct T)
      (sigma tau : expandedMembershipReduct T),
    NoForcesMem p sigma.val.value tau.val.value ↔
      ∀ q : CodedCondition P, SetUniverse.mk q.val ∈ expandedMembershipReduct T →
        q ≤ p → ¬ ForcesMem q sigma.val.value tau.val.value := by
  let := membershipExpansionStructure R f
  intro T P0 O hP hO p hp sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![⟨⟨p.val⟩,hp⟩,sigma,tau,P0,O]
  have ht : atomicNegativeFormula.Realize (fun i => (v i).val) ↔
      atomicNegativeFormula.Realize v :=
    expandedMembershipReduct_map_formula T atomicNegativeFormula v
  rw [atomicNegativeFormula_realize,atomicNegativeFormula_realize] at ht
  have hamb : atomicNegativeClause.Realize Empty.elim (fun i => (v i).val) ↔
      NoForcesMem p sigma.val.value tau.val.value := by
    simp only [atomicNegativeClause,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,CodedCohen.clauseMem_realize,
      CodedCohen.clausePairMem_realize,CodedCohen.clauseRel_realize]
    change (∀ q : SetUniverse, q.value ∈ P0.val.value →
      ZFSet.pair q.value p.val ∈ O.val.value →
      ¬ R 1 q.value sigma.val.value tau.val.value) ↔ _
    simp only [hP,hO,h1]
    rw [noForcesMem_iff]
    constructor
    · intro h q hqp hf
      exact h ⟨q.val⟩ q.mem ((pair_mem_forcingOrderTable q p).mpr hqp) ⟨q.mem,hf⟩
    · intro h q hq hqp hf
      exact h ⟨q.value,hq⟩ ((pair_mem_forcingOrderTable ⟨q.value,hq⟩ p).mp hqp) hf.2
  have hres : atomicNegativeClause.Realize Empty.elim v ↔
      ∀ q : CodedCondition P, SetUniverse.mk q.val ∈ expandedMembershipReduct T →
        q ≤ p → ¬ ForcesMem q sigma.val.value tau.val.value := by
    simp only [atomicNegativeClause,BoundedFormula.realize_all,BoundedFormula.realize_imp,
      BoundedFormula.realize_not,CodedCohen.hull_clauseMem_realize,
      CodedCohen.hull_clausePairMem_realize,CodedCohen.hull_clauseRel_realize]
    change (∀ q : expandedMembershipReduct T, q.val.value ∈ P0.val.value →
      ZFSet.pair q.val.value p.val ∈ O.val.value →
      ¬ R 1 q.val.value sigma.val.value tau.val.value) ↔ _
    simp only [hP,hO,h1]
    constructor
    · intro h q hq hqp hf
      exact h ⟨⟨q.val⟩,hq⟩ q.mem ((pair_mem_forcingOrderTable q p).mpr hqp) ⟨q.mem,hf⟩
    · intro h q hq hqp hf
      exact h ⟨q.val.value,hq⟩ q.property
        ((pair_mem_forcingOrderTable ⟨q.val.value,hq⟩ p).mp hqp) hf.2
  exact hamb.symm.trans (ht.trans hres)

private def compatibilityClause : expandedMembershipLanguage.BoundedFormula Empty 4 :=
  (CodedCohen.clauseMem 4 2 ⊓ (CodedCohen.clausePairMem 3 4 0 ⊓
    CodedCohen.clausePairMem 3 4 1)).ex

private def compatibilityFormula : expandedMembershipLanguage.Formula (Fin 4) :=
  compatibilityClause.toFormula.relabel (Sum.elim Empty.elim id)

private theorem compatibilityFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (v : Fin 4 → A) :
    compatibilityFormula.Realize v ↔ compatibilityClause.Realize Empty.elim v := by
  simp only [compatibilityFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

/-- Original compatibility has an actual original hull witness, obtained from
finite pure membership/order syntax in the same expanded hull. -/
theorem expansion_compatible_hull_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (P O : expandedMembershipReduct T) [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (p q : HullCondition (expandedMembershipReduct T) P.val.value),
    (∃ s : CodedCondition P.val.value, s ≤ p.val ∧ s ≤ q.val) ↔
      ∃ s : HullCondition (expandedMembershipReduct T) P.val.value, s ≤ p ∧ s ≤ q := by
  let := membershipExpansionStructure R f
  intro T P O inst hO p q
  let := expandedMembershipReductStructure T
  let v : Fin 4 → expandedMembershipReduct T :=
    ![hullConditionElement p,hullConditionElement q,P,O]
  have ht : compatibilityFormula.Realize (fun i => (v i).val) ↔
      compatibilityFormula.Realize v :=
    expandedMembershipReduct_map_formula T compatibilityFormula v
  rw [compatibilityFormula_realize,compatibilityFormula_realize] at ht
  have hamb : compatibilityClause.Realize Empty.elim (fun i => (v i).val) ↔
      ∃ s : CodedCondition P.val.value, s ≤ p.val ∧ s ≤ q.val := by
    simp only [compatibilityClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.clauseMem_realize,CodedCohen.clausePairMem_realize]
    change (∃ s : SetUniverse, s.value ∈ P.val.value ∧
      ZFSet.pair s.value p.val.val ∈ O.val.value ∧
      ZFSet.pair s.value q.val.val ∈ O.val.value) ↔ _
    rw [hO]
    constructor
    · rintro ⟨s,hs,hsp,hsq⟩
      exact ⟨⟨s.value,hs⟩,(pair_mem_forcingOrderTable _ _).mp hsp,
        (pair_mem_forcingOrderTable _ _).mp hsq⟩
    · rintro ⟨s,hsp,hsq⟩
      exact ⟨⟨s.val⟩,s.mem,(pair_mem_forcingOrderTable _ _).mpr hsp,
        (pair_mem_forcingOrderTable _ _).mpr hsq⟩
  have hres : compatibilityClause.Realize Empty.elim v ↔
      ∃ s : HullCondition (expandedMembershipReduct T) P.val.value, s ≤ p ∧ s ≤ q := by
    simp only [compatibilityClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.hull_clauseMem_realize,CodedCohen.hull_clausePairMem_realize]
    change (∃ s : expandedMembershipReduct T, s.val.value ∈ P.val.value ∧
      ZFSet.pair s.val.value p.val.val ∈ O.val.value ∧
      ZFSet.pair s.val.value q.val.val ∈ O.val.value) ↔ _
    rw [hO]
    constructor
    · rintro ⟨s,hs,hsp,hsq⟩
      exact ⟨⟨⟨s.val.value,hs⟩,s.property⟩,(pair_mem_forcingOrderTable _ _).mp hsp,
        (pair_mem_forcingOrderTable _ _).mp hsq⟩
    · rintro ⟨s,hsp,hsq⟩
      exact ⟨hullConditionElement s,s.val.mem,(pair_mem_forcingOrderTable _ _).mpr hsp,
        (pair_mem_forcingOrderTable _ _).mpr hsq⟩
  exact hamb.symm.trans (ht.trans hres)

/-- Compatibility is transported to all actual native conditions; the inverse
equivalence covers exactly the original conditions retained in the hull. -/
theorem expansion_compatible_moving_collapse
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (p q : HullCondition (expandedMembershipReduct T) P.val.value),
    letI := movingConditionPreorder e P
    (∃ s : CodedCondition P.val.value, s ≤ p.val ∧ s ≤ q.val) ↔
      ∃ s : CodedCondition (collapseElement e P),
        s ≤ movingConditionEquiv e P p ∧ s ≤ movingConditionEquiv e P q := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO p q
  let := movingConditionPreorder e P
  rw [expansion_compatible_hull_iff R f T P O hO p q]
  let L := movingConditionOrderIso e P
  constructor
  · rintro ⟨s,hsp,hsq⟩
    exact ⟨L s,L.monotone hsp,L.monotone hsq⟩
  · rintro ⟨s,hsp,hsq⟩
    change s ≤ L p at hsp
    change s ≤ L q at hsq
    exact ⟨L.symm s,by simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hsp,
      by simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hsq⟩

/-- Both signs of the original active-entry witness clause restrict exactly to
hull names and hull conditions. Its negative tail remains the original ambient
NoForcesMem predicate, justified by actual elementarity above. -/
theorem expansion_hull_denseWitness_moving_iff
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p sigma tau, R 0 p sigma tau ↔ atomicClausePredicates (P := P) 0 p sigma tau)
    (h1 : ∀ p sigma tau, R 1 p sigma tau ↔ atomicClausePredicates (P := P) 1 p sigma tau) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (P0 O : expandedMembershipReduct T) (_hP : P0.val.value = P)
      (_hO : O.val.value = forcingOrderTable (P := P))
      (positive : Bool) (p : HullCondition (expandedMembershipReduct T) P)
      (sigma tau : expandedMembershipReduct T),
    (∃ rho, ∃ r : CodedCondition P,
      ZFSet.pair rho r.val ∈ (if positive then tau.val.value else sigma.val.value) ∧
      p.val ≤ r ∧ denseWitnessProperty positive p.val sigma.val.value tau.val.value rho) ↔
    ∃ rho : expandedMembershipReduct T, ∃ r : HullCondition (expandedMembershipReduct T) P,
      ZFSet.pair rho.val.value r.val.val ∈
        (if positive then tau.val.value else sigma.val.value) ∧
      p ≤ r ∧ denseWitnessProperty positive p.val sigma.val.value tau.val.value rho.val.value := by
  let := membershipExpansionStructure R f
  intro T P0 O hP hO positive p sigma tau
  let := expandedMembershipReductStructure T
  let v : Fin 5 → expandedMembershipReduct T :=
    ![hullConditionElement p,sigma,tau,P0,O]
  have hv : (fun i => (v i).val) = atomicClauseAssignment p.val sigma.val.value tau.val.value := by
    funext i
    fin_cases i <;> apply SetUniverse.ext <;>
      simp [v,atomicClauseAssignment,hullConditionElement_value,hP,hO]
  have ht : (CodedCohen.denseWitnessFormula positive).Realize (fun i => (v i).val) ↔
      (CodedCohen.denseWitnessFormula positive).Realize v :=
    expandedMembershipReduct_map_formula T (CodedCohen.denseWitnessFormula positive) v
  have hamb : (CodedCohen.denseWitnessFormula positive).Realize
      (atomicClauseAssignment p.val sigma.val.value tau.val.value) ↔
      ∃ rho, ∃ r : CodedCondition P,
        ZFSet.pair rho r.val ∈ (if positive then tau.val.value else sigma.val.value) ∧
        p.val ≤ r ∧ denseWitnessProperty positive p.val sigma.val.value tau.val.value rho := by
    rw [CodedCohen.denseWitnessFormula_realize,CodedCohen.denseWitnessClause_realize R f]
    simp only [h0,h1]
    change (∃ rho r : SetUniverse, r.value ∈ P ∧
      ZFSet.pair rho.value r.value ∈ (if positive then tau.val.value else sigma.val.value) ∧
      ZFSet.pair p.val.val r.value ∈ forcingOrderTable (P := P) ∧
      (if positive then atomicClausePredicates (P := P) 0 p.val.val sigma.val.value rho.value else
        ∀ q : SetUniverse, q.value ∈ P →
          ZFSet.pair q.value p.val.val ∈ forcingOrderTable (P := P) →
          ¬ atomicClausePredicates (P := P) 1 q.value rho.value tau.val.value)) ↔ _
    rw [ambient_guarded_denseWitness_iff SetUniverse.value (fun p => ⟨⟨p.val⟩,rfl⟩)]
    exact ⟨fun ⟨rho,h⟩ => ⟨rho.value,h⟩,fun ⟨rho,h⟩ => ⟨⟨rho⟩,h⟩⟩
  rw [hv,hamb,CodedCohen.denseWitnessFormula_realize,
    CodedCohen.hull_denseWitnessClause_realize R f positive T] at ht
  rw [ht]
  change (∃ rho r : expandedMembershipReduct T, r.val.value ∈ P0.val.value ∧
    ZFSet.pair rho.val.value r.val.value ∈
      (if positive then tau.val.value else sigma.val.value) ∧
    ZFSet.pair p.val.val r.val.value ∈ O.val.value ∧
    (if positive then R 0 p.val.val sigma.val.value rho.val.value else
      ∀ q : expandedMembershipReduct T, q.val.value ∈ P0.val.value →
        ZFSet.pair q.val.value p.val.val ∈ O.val.value →
          ¬ R 1 q.val.value rho.val.value tau.val.value)) ↔ _
  simp only [hP,hO,h0,h1]
  have tail (rho : expandedMembershipReduct T) :
      (if positive then atomicClausePredicates (P := P) 0 p.val.val sigma.val.value rho.val.value else
        ∀ q : expandedMembershipReduct T, q.val.value ∈ P →
          ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) →
            ¬ atomicClausePredicates (P := P) 1 q.val.value rho.val.value tau.val.value) ↔
      denseWitnessProperty positive p.val sigma.val.value tau.val.value rho.val.value := by
    cases positive with
    | true =>
      change (∃ h : p.val.val ∈ P, ForcesEq ⟨p.val.val,h⟩ sigma.val.value rho.val.value) ↔ _
      exact ⟨fun h => h.2,fun h => ⟨p.val.mem,h⟩⟩
    | false =>
      change (∀ q : expandedMembershipReduct T, q.val.value ∈ P →
        ZFSet.pair q.val.value p.val.val ∈ forcingOrderTable (P := P) →
          ¬ atomicClausePredicates (P := P) 1 q.val.value rho.val.value tau.val.value) ↔
        NoForcesMem p.val rho.val.value tau.val.value
      rw [expansion_hull_noForcesMem_restricted_iff R f h1 T P0 O hP hO p.val p.property]
      constructor
      · intro h q hq hqp hf
        exact h (hullConditionElement ⟨q,hq⟩) q.mem
          ((pair_mem_forcingOrderTable q p.val).mpr hqp) ⟨q.mem,hf⟩
      · intro h q hq hqp hf
        exact h ⟨q.val.value,hq⟩ q.property
          ((pair_mem_forcingOrderTable ⟨q.val.value,hq⟩ p.val).mp hqp) hf.2
  constructor
  · rintro ⟨rho,r,hr,he,hpr,ht⟩
    exact ⟨rho,⟨⟨r.val.value,hr⟩,r.property⟩,he,
      (pair_mem_forcingOrderTable _ _).mp hpr,(tail rho).mp ht⟩
  · rintro ⟨rho,r,he,hpr,ht⟩
    exact ⟨rho,hullConditionElement r,r.val.mem,he,
      (pair_mem_forcingOrderTable _ _).mpr hpr,(tail rho).mpr ht⟩

/-- Actual original permanent nonmembership equals the actual native predicate
on the moved poset; ambient off-hull conditions are reflected, not retained. -/
theorem expansion_noForcesMem_moving_collapse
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
      NoForcesMem p.val sigma.val.value tau.val.value ↔
        NoForcesMem (movingConditionEquiv e P p) (collapseElement e sigma) (collapseElement e tau) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 sigma tau p
  let := movingConditionPreorder e P
  rw [expansion_hull_noForcesMem_restricted_iff R f h1 T P O rfl hO p.val p.property,
    noForcesMem_iff]
  let L := movingConditionOrderIso e P
  constructor
  · intro h q hqp hf
    have hqp' : L.symm q ≤ p := by
      change q ≤ L p at hqp
      simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hqp
    apply h (L.symm q).val (L.symm q).property hqp'
    apply (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 sigma tau (L.symm q)).1.mpr
    change ForcesMem (L (L.symm q)) (collapseElement e sigma) (collapseElement e tau)
    simpa only [OrderIso.apply_symm_apply] using hf
  · intro h q hq hqp hf
    let q' : HullCondition (expandedMembershipReduct T) P.val.value := ⟨q,hq⟩
    have hf' := (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 sigma tau q').1.mp hf
    exact h (L q') (L.monotone hqp) hf'

/-- Positive active-entry witnesses are transported to all actual native
conditions and arbitrary raw native names. -/
theorem expansion_memWitness_moving_collapse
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
      MemWitness sigma.val.value tau.val.value p.val ↔
        MemWitness (collapseElement e sigma) (collapseElement e tau) (movingConditionEquiv e P p) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 sigma tau p
  let := movingConditionPreorder e P
  have hw := expansion_hull_denseWitness_moving_iff R f h0 h1 T P O rfl hO true p sigma tau
  simp only [denseWitnessProperty,↓reduceIte] at hw
  rw [memWitness_iff,hw,memWitness_iff]
  let L := movingConditionOrderIso e P
  constructor
  · rintro ⟨rho,r,he,hr,hforce⟩
    exact ⟨collapseElement e rho,L r,
      (pair_movingCondition_mem_collapseElement_iff e P rho tau r).mpr he,L.monotone hr,
      (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 sigma rho p).2.mp hforce⟩
  · rintro ⟨x,r,he,hr,hforce⟩
    obtain ⟨rho,hrho,he'⟩ := pair_movingCondition_mem_collapseElement_lift e P tau r he
    change L p ≤ r at hr
    refine ⟨rho,L.symm r,he',?_,?_⟩
    · simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hr
    · apply (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 sigma rho p).2.mpr
      simpa only [hrho] using hforce

/-- All three equality-decision alternatives transport to the actual moved
poset, including both original ambient permanent-nonmembership branches. -/
theorem expansion_eqDecisionPred_moving_collapse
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
      EqDecisionPred sigma.val.value tau.val.value p.val ↔
        EqDecisionPred (collapseElement e sigma) (collapseElement e tau) (movingConditionEquiv e P p) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 sigma tau p
  let := movingConditionPreorder e P
  let L := movingConditionOrderIso e P
  have hneg (sigma tau : expandedMembershipReduct T) :
      (∃ rho, ∃ r : CodedCondition P.val.value,
        ZFSet.pair rho r.val ∈ sigma.val.value ∧ p.val ≤ r ∧
          NoForcesMem p.val rho tau.val.value) ↔
      ∃ x, ∃ r : CodedCondition (collapseElement e P),
        ZFSet.pair x r.val ∈ collapseElement e sigma ∧ L p ≤ r ∧
          NoForcesMem (L p) x (collapseElement e tau) := by
    have hw := expansion_hull_denseWitness_moving_iff R f h0 h1 T P O rfl hO false p sigma tau
    simp only [denseWitnessProperty,Bool.false_eq_true,↓reduceIte] at hw
    rw [hw]
    constructor
    · rintro ⟨rho,r,he,hr,hforce⟩
      exact ⟨collapseElement e rho,L r,
        (pair_movingCondition_mem_collapseElement_iff e P rho sigma r).mpr he,L.monotone hr,
        (expansion_noForcesMem_moving_collapse R f T e P O hO h0 h1 rho tau p).mp hforce⟩
    · rintro ⟨x,r,he,hr,hforce⟩
      obtain ⟨rho,hrho,he'⟩ := pair_movingCondition_mem_collapseElement_lift e P sigma r he
      refine ⟨rho,L.symm r,he',?_,?_⟩
      · simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hr
      · apply (expansion_noForcesMem_moving_collapse R f T e P O hO h0 h1 rho tau p).mpr
        change NoForcesMem (L p) (collapseElement e rho) (collapseElement e tau)
        simpa only [hrho] using hforce
  rw [eqDecisionPred_iff,eqDecisionPred_iff]
  exact or_congr (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 sigma tau p).2
    (or_congr (hneg sigma tau) (hneg tau sigma))

/-- Actual collapse preserves subset inclusion without fixing either set. -/
theorem collapseElement_subset_of_subset
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (A B : S) (h : A.val.value ⊆ B.val.value) :
    collapseElement e A ⊆ collapseElement e B := by
  intro x hx
  obtain ⟨y,hy,he⟩ := (mem_collapseElement e A x).mp hx
  exact (mem_collapseElement e B x).mpr ⟨y,h hy,he⟩

/-- The actual original membership-witness dense-code object collapses to the
actual native dense set. Neither original set is asserted fixed. -/
theorem expansion_memWitnessDense_moving_collapse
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
      (p : HullCondition (expandedMembershipReduct T) P.val.value)
      (D : expandedMembershipReduct T)
      (_hD : D.val.value = memWitnessDense p.val sigma.val.value tau.val.value),
      letI := movingConditionPreorder e P
      collapseElement e D =
        memWitnessDense (movingConditionEquiv e P p) (collapseElement e sigma) (collapseElement e tau) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 sigma tau p D hD
  let := movingConditionPreorder e P
  have hsub : collapseElement e D ⊆ collapseElement e P :=
    collapseElement_subset_of_subset e D P (by rw [hD]; exact memWitnessDense_subset _ _ _)
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ collapseElement e P
  · let q : CodedCondition (collapseElement e P) := ⟨x,hx⟩
    let r := (movingConditionEquiv e P).symm q
    have he : (movingConditionEquiv e P r).val = x :=
      congrArg CodedCondition.val ((movingConditionEquiv e P).apply_symm_apply q)
    rw [← he]
    change collapseElement e (hullConditionElement r) ∈ collapseElement e D ↔ _
    rw [collapseElement_mem_iff,hullConditionElement_value,hD,mem_memWitnessDense,mem_memWitnessDense]
    apply or_congr
    · exact not_congr (expansion_compatible_moving_collapse R f T e P O hO r p)
    · exact expansion_memWitness_moving_collapse R f T e P O hO h0 h1 sigma tau r
  · exact iff_of_false (fun h => hx (hsub h))
      (fun h => hx (memWitnessDense_subset _ _ _ h))

/-- The actual original equality-decision dense-code object collapses to its
actual native operator output on the moved poset and collapsed raw names. -/
theorem expansion_EqDecision_moving_collapse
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
      (D : expandedMembershipReduct T)
      (_hD : D.val.value = EqDecision (P := P.val.value) sigma.val.value tau.val.value),
      letI := movingConditionPreorder e P
      collapseElement e D = EqDecision (P := collapseElement e P)
        (collapseElement e sigma) (collapseElement e tau) := by
  let := membershipExpansionStructure R f
  intro T e P O inst hO h0 h1 sigma tau D hD
  let := movingConditionPreorder e P
  have hsub : collapseElement e D ⊆ collapseElement e P :=
    collapseElement_subset_of_subset e D P (by rw [hD]; exact EqDecision_subset _ _)
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ collapseElement e P
  · let q : CodedCondition (collapseElement e P) := ⟨x,hx⟩
    let r := (movingConditionEquiv e P).symm q
    have he : (movingConditionEquiv e P r).val = x :=
      congrArg CodedCondition.val ((movingConditionEquiv e P).apply_symm_apply q)
    rw [← he]
    change collapseElement e (hullConditionElement r) ∈ collapseElement e D ↔ _
    rw [collapseElement_mem_iff,hullConditionElement_value,hD,mem_EqDecision,mem_EqDecision]
    exact expansion_eqDecisionPred_moving_collapse R f T e P O hO h0 h1 sigma tau r
  · exact iff_of_false (fun h => hx (hsub h))
      (fun h => hx (EqDecision_subset _ _ h))

end TuringJump.Models.SetForcing
