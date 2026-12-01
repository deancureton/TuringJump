module

public import TuringJump.Models.Collapse.CheckNames

/-! Exact transport of name entries through the actual transitive collapse.
No preservation of a forcing predicate is assumed here. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

theorem collapseElement_injective
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) :
    Function.Injective (collapseElement e) := by
  intro x y h
  exact e.symm.injective (modelCollapse_injective e h)

/-- Ordered-pair membership is retained exactly for original hull parameters. -/
theorem pair_mem_collapseElement_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (x p τ : S) :
    ZFSet.pair (collapseElement e x) (collapseElement e p) ∈ collapseElement e τ ↔
      ZFSet.pair x.val.value p.val.value ∈ τ.val.value := by
  let q : S := ⟨⟨ZFSet.pair x.val.value p.val.value⟩,elementary_pair_mem S x p⟩
  have hq := collapseElement_pair e x p q rfl
  rw [← hq, collapseElement_mem_iff]

/-- Every actual pair entry of a collapsed name comes from original hull
parameters, with the original pair entry retained. -/
theorem pair_mem_collapseElement_lift
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (τ : S) {x p : ZFSet}
    (h : ZFSet.pair x p ∈ collapseElement e τ) :
    ∃ X P : S, collapseElement e X = x ∧ collapseElement e P = p ∧
      ZFSet.pair X.val.value P.val.value ∈ τ.val.value := by
  have ht : (transitiveModelSet e).IsTransitive := transitiveModelSet_transitive e
  have hτ : collapseElement e τ ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm τ,rfl⟩
  have hpair := ht _ hτ h
  have hx : x ∈ transitiveModelSet e := by
    apply ht ({x} : ZFSet) (ht _ hpair (by simp [ZFSet.pair]))
    simp
  have hp : p ∈ transitiveModelSet e := by
    apply ht ({x,p} : ZFSet) (ht _ hpair (by simp [ZFSet.pair]))
    simp
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
  obtain ⟨j,hj⟩ := (mem_collapseRange _ _).mp hp
  have hi' : collapseElement e (e i) = x := by simpa only [collapseElement, e.symm_apply_apply, modelCollapse] using hi
  have hj' : collapseElement e (e j) = p := by simpa only [collapseElement, e.symm_apply_apply, modelCollapse] using hj
  exact ⟨e i,e j,hi',hj', (pair_mem_collapseElement_iff e (e i) (e j) τ).mp
    (by simpa only [hi',hj'] using h)⟩

end TuringJump.Models
