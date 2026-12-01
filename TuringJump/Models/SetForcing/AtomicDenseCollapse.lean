module

public import TuringJump.Models.SetForcing.AtomicDenseHull

/-! Exact original atomic dense-code transport for arbitrary old set-coded
preorders. The actual old transitive set retains and fixes every condition;
original expanded elementarity retains all name witnesses. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem expansion_memWitness_expandedHull_collapse (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T) (q : CodedCondition P),
    MemWitness σ.val.value τ.val.value q ↔
      MemWitness (collapseElement e σ) (collapseElement e τ) q := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO σ τ q
  rw [expansion_hull_memWitness_iff R f h0 h1 T (hS P hP) hO (fun p => (fixedConditionHull hA hS hP p).property),
    memWitness_iff]
  constructor
  · rintro ⟨ρ,r,he,hr,hforce⟩
    exact ⟨collapseElement e ρ,r,
      (pair_fixedCondition_mem_collapseElement_iff e hA hS hP ρ τ r).mpr he,hr,
      (expansion_atomicForcing_collapse R f h0 h1 T e A hA hS hP hO σ ρ q).2.mp hforce⟩
  · rintro ⟨x,r,he,hr,hforce⟩
    obtain ⟨ρ,hρ,he'⟩ := pair_fixedCondition_mem_collapseElement_lift e hA hS hP τ r he
    refine ⟨ρ,r,he',hr,?_⟩
    apply (expansion_atomicForcing_collapse R f h0 h1 T e A hA hS hP hO σ ρ q).2.mpr
    simpa only [hρ] using hforce

theorem expansion_noForcesMem_expandedHull_collapse (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T) (p : CodedCondition P),
    NoForcesMem p σ.val.value τ.val.value ↔
      NoForcesMem p (collapseElement e σ) (collapseElement e τ) := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO σ τ p
  simp only [noForcesMem_iff]
  exact forall_congr' fun q => imp_congr_right fun _ =>
    not_congr (expansion_atomicForcing_collapse R f h0 h1 T e A hA hS hP hO σ τ q).1

theorem expansion_eqDecisionPred_expandedHull_collapse (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T) (p : CodedCondition P),
    EqDecisionPred σ.val.value τ.val.value p ↔
      EqDecisionPred (collapseElement e σ) (collapseElement e τ) p := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO σ τ p
  have hneg (σ τ : expandedMembershipReduct T) :
      (∃ ρ : expandedMembershipReduct T, ∃ r : CodedCondition P,
        ZFSet.pair ρ.val.value r.val ∈ σ.val.value ∧ p ≤ r ∧
        NoForcesMem p ρ.val.value τ.val.value) ↔
      ∃ x, ∃ r : CodedCondition P,
        ZFSet.pair x r.val ∈ collapseElement e σ ∧ p ≤ r ∧
        NoForcesMem p x (collapseElement e τ) := by
    constructor
    · rintro ⟨ρ,r,he,hr,hforce⟩
      exact ⟨collapseElement e ρ,r,
        (pair_fixedCondition_mem_collapseElement_iff e hA hS hP ρ σ r).mpr he,hr,
        (expansion_noForcesMem_expandedHull_collapse R f h0 h1 T e A hA hS hP hO ρ τ p).mp hforce⟩
    · rintro ⟨x,r,he,hr,hforce⟩
      obtain ⟨ρ,hρ,he'⟩ := pair_fixedCondition_mem_collapseElement_lift e hA hS hP σ r he
      refine ⟨ρ,r,he',hr,?_⟩
      apply (expansion_noForcesMem_expandedHull_collapse R f h0 h1 T e A hA hS hP hO ρ τ p).mpr
      simpa only [hρ] using hforce
  rw [expansion_hull_eqDecisionPred_iff R f h0 h1 T (hS P hP) hO (fun p => (fixedConditionHull hA hS hP p).property),
    eqDecisionPred_iff]
  exact or_congr (expansion_atomicForcing_collapse R f h0 h1 T e A hA hS hP hO σ τ p).2
    (or_congr (hneg σ τ) (hneg τ σ))


theorem expansion_memWitnessDense_expandedHull_eq (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T) (p : CodedCondition P),
    memWitnessDense p σ.val.value τ.val.value =
      memWitnessDense p (collapseElement e σ) (collapseElement e τ) := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO σ τ p
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ P
  · let q : CodedCondition P := ⟨x,hx⟩
    change q.val ∈ _ ↔ q.val ∈ _
    rw [mem_memWitnessDense,mem_memWitnessDense]
    exact or_congr Iff.rfl (expansion_memWitness_expandedHull_collapse R f h0 h1 T e A hA hS hP hO σ τ q)
  · exact iff_of_false (fun h => hx (memWitnessDense_subset p _ _ h))
      (fun h => hx (memWitnessDense_subset p _ _ h))

theorem expansion_EqDecision_expandedHull_eq (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (h0 : ∀ p σ τ, R 0 p σ τ ↔ (atomicClausePredicates (P := P)) 0 p σ τ)
    (h1 : ∀ p σ τ, R 1 p σ τ ↔ (atomicClausePredicates (P := P)) 1 p σ τ) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (A : ZFSet) (_hA : A.IsTransitive)
      (_hS : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hP : P ∈ A)
      (_hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (σ τ : expandedMembershipReduct T),
    (EqDecision (P := P)) σ.val.value τ.val.value =
      (EqDecision (P := P)) (collapseElement e σ) (collapseElement e τ) := by
  let := membershipExpansionStructure R f
  intro T e A hA hS hP hO σ τ
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ P
  · let q : CodedCondition P := ⟨x,hx⟩
    change q.val ∈ _ ↔ q.val ∈ _
    rw [mem_EqDecision,mem_EqDecision]
    exact expansion_eqDecisionPred_expandedHull_collapse R f h0 h1 T e A hA hS hP hO σ τ q
  · exact iff_of_false (fun h => hx ((EqDecision_subset (P := P)) _ _ h))
      (fun h => hx ((EqDecision_subset (P := P)) _ _ h))

end TuringJump.Models.SetForcing
