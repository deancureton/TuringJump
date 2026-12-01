module

public import TuringJump.Models.SetForcing.Atomic

/-! Actual original-universe dense sets for the atomic forcing clauses.
No internal-model definability or truth lemma is assumed. -/

public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- An active membership entry with forced equality to its child. -/
def MemWitness (σ τ : ZFSet) (q : CodedCondition P) : Prop :=
  ∃ ρ, ∃ r : CodedCondition P,
    ZFSet.pair ρ r.val ∈ τ ∧ q ≤ r ∧ ForcesEq q σ ρ

theorem memWitness_iff (σ τ : ZFSet) (q : CodedCondition P) :
    MemWitness σ τ q ↔ ∃ ρ, ∃ r : CodedCondition P,
      ZFSet.pair ρ r.val ∈ τ ∧ q ≤ r ∧ ForcesEq q σ ρ := Iff.rfl


private noncomputable def conditionSubset (A : CodedCondition P → Prop) : ZFSet :=
  ZFSet.sep (fun x => ∃ q : CodedCondition P, q.val = x ∧ A q) P

omit [Preorder (CodedCondition P)] in
private theorem mem_conditionSubset (A : CodedCondition P → Prop)
    (q : CodedCondition P) : q.val ∈ conditionSubset A ↔ A q := by
  rw [conditionSubset,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,r,hr,hA⟩
    have : r = q := CodedCondition.ext hr
    exact this ▸ hA
  · exact fun h => ⟨q.mem,q,rfl,h⟩

/-- Incompatibility with the starting condition, or an actual positive witness. -/
noncomputable def memWitnessDense (p : CodedCondition P) (σ τ : ZFSet) : ZFSet :=
  conditionSubset (fun q => (¬ ∃ s, s ≤ q ∧ s ≤ p) ∨ MemWitness σ τ q)

theorem mem_memWitnessDense (p q : CodedCondition P) (σ τ : ZFSet) :
    q.val ∈ memWitnessDense p σ τ ↔
      (¬ ∃ s, s ≤ q ∧ s ≤ p) ∨ MemWitness σ τ q :=
  mem_conditionSubset _ q

theorem memWitnessDense_subset (p : CodedCondition P) (σ τ : ZFSet) :
    memWitnessDense p σ τ ⊆ P := by
  unfold memWitnessDense conditionSubset
  exact ZFSet.sep_subset

theorem memWitnessDense_dense {p : CodedCondition P} {σ τ : ZFSet}
    (h : ForcesMem p σ τ) : CodedDense P (memWitnessDense p σ τ) := by
  classical
  intro q
  by_cases hc : ∃ s, s ≤ q ∧ s ≤ p
  · obtain ⟨s,hsq,hsp⟩ := hc
    obtain ⟨t,hts,ρ,r,hr,htr,he⟩ := (forcesMem_iff p σ τ).mp h s hsp
    exact ⟨t,hts.trans hsq,(mem_memWitnessDense p t σ τ).mpr
      (Or.inr ⟨ρ,r,hr,htr,he⟩)⟩
  · exact ⟨q,le_rfl,(mem_memWitnessDense p q σ τ).mpr (Or.inl hc)⟩


theorem memWitness_of_filter_meets (F : Order.PFilter (CodedCondition P))
    {p : CodedCondition P} {σ τ : ZFSet} (hp : p ∈ F)
    (hmeet : ∃ q ∈ F, q.val ∈ memWitnessDense p σ τ) :
    ∃ q ∈ F, MemWitness σ τ q := by
  obtain ⟨q,hq,hD⟩ := hmeet
  rcases (mem_memWitnessDense p q σ τ).mp hD with h | h
  · obtain ⟨s,_,hsq,hsp⟩ := F.directed q hq p hp
    exact (h ⟨s,hsq,hsp⟩).elim
  · exact ⟨q,hq,h⟩

/-- Membership is permanently unforceable below this condition. -/
def NoForcesMem (p : CodedCondition P) (σ τ : ZFSet) : Prop :=
  ∀ q, q ≤ p → ¬ ForcesMem q σ τ


theorem exists_noForcesMem_of_not {p : CodedCondition P} {σ τ : ZFSet}
    (h : ¬ ForcesMem p σ τ) : ∃ q, q ≤ p ∧ NoForcesMem q σ τ := by
  classical
  rw [forcesMem_iff] at h
  push Not at h
  obtain ⟨q,hqp,hq⟩ := h
  refine ⟨q,hqp,?_⟩
  intro s hsq hs
  obtain ⟨t,hts,ρ,r,hr,htr,he⟩ := (forcesMem_iff s σ τ).mp hs s le_rfl
  exact hq t (hts.trans hsq) ρ r hr htr he

/-- The explicit equality or permanent active-entry counterexample alternatives. -/
def EqDecisionPred (σ τ : ZFSet) (p : CodedCondition P) : Prop :=
  ForcesEq p σ τ ∨
    (∃ ρ, ∃ r : CodedCondition P,
      ZFSet.pair ρ r.val ∈ σ ∧ p ≤ r ∧ NoForcesMem p ρ τ) ∨
    (∃ ρ, ∃ r : CodedCondition P,
      ZFSet.pair ρ r.val ∈ τ ∧ p ≤ r ∧ NoForcesMem p ρ σ)

theorem eqDecisionPred_iff (σ τ : ZFSet) (p : CodedCondition P) :
    EqDecisionPred σ τ p ↔ ForcesEq p σ τ ∨
      (∃ ρ, ∃ r : CodedCondition P,
        ZFSet.pair ρ r.val ∈ σ ∧ p ≤ r ∧ NoForcesMem p ρ τ) ∨
      (∃ ρ, ∃ r : CodedCondition P,
        ZFSet.pair ρ r.val ∈ τ ∧ p ≤ r ∧ NoForcesMem p ρ σ) := Iff.rfl

theorem noForcesMem_iff (p : CodedCondition P) (σ τ : ZFSet) :
    NoForcesMem p σ τ ↔ ∀ q, q ≤ p → ¬ ForcesMem q σ τ := Iff.rfl

noncomputable def EqDecision (σ τ : ZFSet) : ZFSet := conditionSubset (EqDecisionPred (P := P) σ τ)

theorem mem_EqDecision (p : CodedCondition P) (σ τ : ZFSet) :
    p.val ∈ EqDecision (P := P) σ τ ↔ EqDecisionPred σ τ p := mem_conditionSubset _ p

theorem EqDecision_subset (σ τ : ZFSet) : EqDecision (P := P) σ τ ⊆ P :=
  by
    unfold EqDecision conditionSubset
    exact ZFSet.sep_subset

theorem EqDecision_dense (σ τ : ZFSet) : CodedDense P (EqDecision (P := P) σ τ) := by
  classical
  intro p
  by_cases h : ForcesEq p σ τ
  · exact ⟨p,le_rfl,(mem_EqDecision p σ τ).mpr (Or.inl h)⟩
  · rw [forcesEq_iff] at h
    rw [not_and_or] at h
    push Not at h
    rcases h with h | h
    · obtain ⟨ρ,r,hr,q,hqp,hqr,hneg⟩ := h
      obtain ⟨s,hsq,hs⟩ := exists_noForcesMem_of_not hneg
      exact ⟨s,hsq.trans hqp,(mem_EqDecision s σ τ).mpr
        (Or.inr (Or.inl ⟨ρ,r,hr,hsq.trans hqr,hs⟩))⟩
    · obtain ⟨ρ,r,hr,q,hqp,hqr,hneg⟩ := h
      obtain ⟨s,hsq,hs⟩ := exists_noForcesMem_of_not hneg
      exact ⟨s,hsq.trans hqp,(mem_EqDecision s σ τ).mpr
        (Or.inr (Or.inr ⟨ρ,r,hr,hsq.trans hqr,hs⟩))⟩


end TuringJump.Models.SetForcing
