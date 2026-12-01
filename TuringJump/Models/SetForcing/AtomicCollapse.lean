module

public import TuringJump.Models.Elementary.FixedConditionHull
public import TuringJump.Models.SetForcing.Atomic

/-! Transport of the actual recursively constructed forcing predicates through
collapse, from exact hull clauses. Expanded elementarity supplies these clauses
separately; they are displayed here rather than hidden in a model structure. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem atomicForcing_collapse_of_hull_clauses
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (hMem : ∀ (σ τ : S) (p : CodedCondition P), ForcesMem p σ.val.value τ.val.value ↔
      ∀ q, q ≤ p → ∃ s, s ≤ q ∧ ∃ ρ : S, ∃ r : CodedCondition P,
        ZFSet.pair ρ.val.value r.val ∈ τ.val.value ∧ s ≤ r ∧
          ForcesEq s σ.val.value ρ.val.value)
    (hEq : ∀ (σ τ : S) (p : CodedCondition P), ForcesEq p σ.val.value τ.val.value ↔
      (∀ (ρ : S) (r : CodedCondition P),
        ZFSet.pair ρ.val.value r.val ∈ σ.val.value →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ.val.value τ.val.value) ∧
      (∀ (ρ : S) (r : CodedCondition P),
        ZFSet.pair ρ.val.value r.val ∈ τ.val.value →
        ∀ q, q ≤ p → q ≤ r → ForcesMem q ρ.val.value σ.val.value)) :
    ∀ (σ τ : S) (p : CodedCondition P),
      (ForcesMem p σ.val.value τ.val.value ↔
        ForcesMem p (collapseElement e σ) (collapseElement e τ)) ∧
      (ForcesEq p σ.val.value τ.val.value ↔
        ForcesEq p (collapseElement e σ) (collapseElement e τ)) := by
  have hall : ∀ a b, ∀ σ τ : S, σ.val.value = a → τ.val.value = b → ∀ p : CodedCondition P,
      (ForcesMem p a b ↔ ForcesMem p (collapseElement e σ) (collapseElement e τ)) ∧
      (ForcesEq p a b ↔ ForcesEq p (collapseElement e σ) (collapseElement e τ)) := by
    intro a b
    apply CodedCohen.namePair_induction
      (fun a b => ∀ σ τ : S, σ.val.value = a → τ.val.value = b → ∀ p : CodedCondition P,
        (ForcesMem p a b ↔ ForcesMem p (collapseElement e σ) (collapseElement e τ)) ∧
        (ForcesEq p a b ↔ ForcesEq p (collapseElement e σ) (collapseElement e τ)))
    intro a b ihA ihB σ τ ha hb p
    subst a b
    constructor
    · rw [hMem,forcesMem_iff]
      constructor
      · intro h q hq
        obtain ⟨s,hs,ρ,r,he,hr,hforce⟩ := h q hq
        exact ⟨s,hs,collapseElement e ρ,r,
          (pair_fixedCondition_mem_collapseElement_iff e hA hS hP ρ τ r).mpr he,hr,
          ((ihB ρ.val.value ⟨r.val,he⟩).1 σ ρ rfl rfl s).2.mp hforce⟩
      · intro h q hq
        obtain ⟨s,hs,x,r,he,hr,hforce⟩ := h q hq
        obtain ⟨ρ,hρ,he'⟩ := pair_fixedCondition_mem_collapseElement_lift e hA hS hP τ r he
        refine ⟨s,hs,ρ,r,he',hr,?_⟩
        apply ((ihB ρ.val.value ⟨r.val,he'⟩).1 σ ρ rfl rfl s).2.mpr
        simpa only [hρ] using hforce
    · rw [hEq,forcesEq_iff]
      apply and_congr
      · constructor
        · intro h x r he q hqp hqr
          obtain ⟨ρ,hρ,he'⟩ := pair_fixedCondition_mem_collapseElement_lift e hA hS hP σ r he
          have hf := ((ihA ρ.val.value ⟨r.val,he'⟩).1 ρ τ rfl rfl q).1.mp
            (h ρ r he' q hqp hqr)
          simpa only [hρ] using hf
        · intro h ρ r he q hqp hqr
          apply ((ihA ρ.val.value ⟨r.val,he⟩).1 ρ τ rfl rfl q).1.mpr
          exact h (collapseElement e ρ) r
            ((pair_fixedCondition_mem_collapseElement_iff e hA hS hP ρ σ r).mpr he) q hqp hqr
      · constructor
        · intro h x r he q hqp hqr
          obtain ⟨ρ,hρ,he'⟩ := pair_fixedCondition_mem_collapseElement_lift e hA hS hP τ r he
          have hf := ((ihB ρ.val.value ⟨r.val,he'⟩).2 ρ σ rfl rfl q).1.mp
            (h ρ r he' q hqp hqr)
          simpa only [hρ] using hf
        · intro h ρ r he q hqp hqr
          apply ((ihB ρ.val.value ⟨r.val,he⟩).2 ρ σ rfl rfl q).1.mpr
          exact h (collapseElement e ρ) r
            ((pair_fixedCondition_mem_collapseElement_iff e hA hS hP ρ τ r).mpr he) q hqp hqr
  intro σ τ p
  exact hall σ.val.value τ.val.value σ τ rfl rfl p

end TuringJump.Models.SetForcing
