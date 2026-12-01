module

public import TuringJump.Models.Collapse.FixedSubmodel

/-! Original forcing labels in a retained old transitive set. There is no
assumption that all labels in the ambient universe form a countable set. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

/-- The actual original condition, represented in the hull. -/
def fixedConditionHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (p : CodedCondition P) : S :=
  ⟨⟨p.val⟩, hS p.val (hA P hP p.mem)⟩

@[simp] theorem fixedConditionHull_value
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (p : CodedCondition P) :
    (fixedConditionHull hA hS hP p).val.value = p.val := rfl

@[simp] theorem collapseElement_fixedConditionHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (p : CodedCondition P) :
    collapseElement e (fixedConditionHull hA hS hP p) = p.val :=
  collapseElement_fixed_of_transitive e hA hS _ (hA P hP p.mem)

/-- Any original hull subset of the old poset is fixed, whether or not
that subset itself is an element of the old model. -/
theorem collapseElement_fixed_subset
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (D : S) (hD : D.val.value ⊆ P) :
    collapseElement e D = D.val.value := by
  apply collapseElement_fixed_of_members e D
  · intro z hz
    exact hS z (hA P hP (hD hz))
  · intro Y hy
    exact collapseElement_fixed_of_transitive e hA hS Y (hA P hP (hD hy))


/-- Exact pair-entry transport with any original condition label from the old
poset; no numeral coding of labels is needed. -/
theorem pair_fixedCondition_mem_collapseElement_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (σ τ : S) (p : CodedCondition P) :
    ZFSet.pair (collapseElement e σ) p.val ∈ collapseElement e τ ↔
      ZFSet.pair σ.val.value p.val ∈ τ.val.value := by
  simpa only [collapseElement_fixedConditionHull, fixedConditionHull_value] using
    pair_mem_collapseElement_iff e σ (fixedConditionHull hA hS hP p) τ

/-- A collapsed entry carrying an original condition has exactly that label
before collapse, by injectivity of the actual collapse. -/
theorem pair_fixedCondition_mem_collapseElement_lift
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {A P : ZFSet} (hA : A.IsTransitive)
    (hS : ∀ x ∈ A, SetUniverse.mk x ∈ S) (hP : P ∈ A)
    (τ : S) {ρ : ZFSet} (p : CodedCondition P)
    (h : ZFSet.pair ρ p.val ∈ collapseElement e τ) :
    ∃ σ : S, collapseElement e σ = ρ ∧
      ZFSet.pair σ.val.value p.val ∈ τ.val.value := by
  obtain ⟨σ, r, hσ, hr, he⟩ := pair_mem_collapseElement_lift e τ h
  have hr' : r = fixedConditionHull hA hS hP p := collapseElement_injective e
    (hr.trans (collapseElement_fixedConditionHull e hA hS hP p).symm)
  subst r
  exact ⟨σ, hσ, he⟩

end TuringJump.Models
