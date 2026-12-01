module

public import TuringJump.Models.Cohen.ValuationGraphCollapse

/-! Native ground membership of the actual valuation graph name, from the
concrete original operators retained by expanded elementary hulls. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

theorem valuationGraphName_mem_of_hull_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hcheck : ∀ top x : S, SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ S)
    (huncheck : ∀ top x : S, SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ S)
    (hgraph : ∀ top B : S, SetUniverse.mk (valuationGraphName top.val.value B.val.value) ∈ S)
    (hunentry : ∀ top x : S, SetUniverse.mk (valuationGraphUnentry top.val.value x.val.value) ∈ S) :
    ∀ top ∈ transitiveModelSet e, ∀ B ∈ transitiveModelSet e,
      valuationGraphName top B ∈ transitiveModelSet e := by
  intro top htop B hB
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp htop
  obtain ⟨j,hj⟩ := (mem_collapseRange _ _).mp hB
  have ht : collapseElement e (e i) = top := by
    simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi
  have hb : collapseElement e (e j) = B := by
    simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hj
  let W : S := ⟨⟨valuationGraphName (e i).val.value (e j).val.value⟩,hgraph (e i) (e j)⟩
  have hw : collapseElement e W ∈ transitiveModelSet e :=
    (mem_collapseRange _ _).mpr ⟨e.symm W,rfl⟩
  rw [collapseElement_valuationGraphName e hcheck huncheck hunentry (e i) (e j) W rfl,ht,hb] at hw
  exact hw

end TuringJump.Models
