module

public import TuringJump.Models.NatSet.PersistentGraphCapture

/-! Original graph bounds and extension agreement for the reflected negative
assertion. These concern actual canonical sets, independent of any model. -/
@[expose] public section
namespace TuringJump.Models

theorem canonicalDegreeMapGraph_subset_prod {I : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I) (D : ZFSet)
    (hD : ∀ a : I, SetDegreeObjects.degreeObject a.val ∈ D) :
    canonicalDegreeMapGraph hI rho ⊆ ZFSet.prod D D := by
  intro z hz
  obtain ⟨a,rfl⟩ := (mem_canonicalDegreeMapGraph hI rho z).mp hz
  exact ZFSet.pair_mem_prod.mpr ⟨hD a,hD (rho a)⟩

/-- Literal subset of original graph sets is exactly agreement on every
original ideal element, not just an enumeration of selected names. -/
theorem canonicalDegreeMapGraph_subset_iff
    {I J : Order.Ideal ClassicalDegree}
    (hI : (I : Set ClassicalDegree).Countable) (hJ : (J : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (sigma : J ≃o J) (hIJ : I ≤ J) :
    canonicalDegreeMapGraph hI rho ⊆ canonicalDegreeMapGraph hJ sigma ↔
      ∀ a : I, (sigma ⟨a.val,hIJ a.property⟩).val = (rho a).val := by
  constructor
  · intro h a
    have hp := h ((mem_canonicalDegreeMapGraph hI rho _).mpr ⟨a,rfl⟩)
    obtain ⟨b,hb⟩ := (mem_canonicalDegreeMapGraph hJ sigma _).mp hp
    obtain ⟨hba,hout⟩ := ZFSet.pair_inj.mp hb
    have hba' : b = ⟨a.val,hIJ a.property⟩ :=
      Subtype.ext (SetDegreeObjects.degreeObject_injective hba)
    simpa only [hba'] using SetDegreeObjects.degreeObject_injective hout
  · intro h z hz
    obtain ⟨a,rfl⟩ := (mem_canonicalDegreeMapGraph hI rho z).mp hz
    apply (mem_canonicalDegreeMapGraph hJ sigma _).mpr
    exact ⟨⟨a.val,hIJ a.property⟩,by rw [h a]⟩

end TuringJump.Models
