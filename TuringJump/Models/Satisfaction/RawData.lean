module

import TuringJump.Models.ZF.Transitive

public import TuringJump.Models.Satisfaction.IterationDefinition
public import TuringJump.Models.Satisfaction.StateFormula
public import TuringJump.Models.Satisfaction.StepInternal
public import TuringJump.Coding.Membership.TransitiveWellFoundedRank

/-! Finite formulas, carriers, and parameters for extracting raw satisfaction
from the joint-state iteration. These are the data used by the internal
bounded-recursion construction. -/

@[expose] public section
namespace TuringJump.Models.SetSatisfaction
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded


/-- One literal formula for raw truth, with the actual iteration graph as its
only set parameter. Candidate z is read from a genuine prior truth component. -/
noncomputable def rawTruthFromGraphFormula {α : Type} (G z : α) : membershipLanguage.Formula α :=
  (selectionFormula (Sum.inl G) (Sum.inr (0 : Fin 4)) (Sum.inr 1) ⊓
    (stateComponentsFormula (Sum.inr 1) (Sum.inr 0) (Sum.inr 2) (Sum.inr 3) ⊓
      memFormula (Sum.inl z) (Sum.inr 3))).iExs (Fin 4)




/-- Every actual component is present because its actual nested-pair state is
an entry of the given graph, rather than because truth closure was assumed. -/
theorem actualState_components_mem {M B G : ZFSet} (hM : M.IsTransitive)
    (hG : G ∈ M)
    (hgraph : ∀ z : ZFSet, z ∈ G ↔
      ∃ k : ℕ, z = ZFSet.pair (finiteOrdinal k).value (actualState B k)) (k : ℕ) :
    (finiteOrdinal k).value ∈ M ∧ actualState B k ∈ M ∧
      validityApproxSet k ∈ M ∧ truthApproxSet B k ∈ M := by
  have he : ZFSet.pair (finiteOrdinal k).value (actualState B k) ∈ M :=
    hM _ hG ((hgraph _).mpr ⟨k,rfl⟩)
  obtain ⟨hk,hs⟩ := ZFSet.IsTransitive.pair_mem hM he
  have hs' : ZFSet.pair (finiteOrdinal k).value
      (ZFSet.pair (validityApproxSet k) (truthApproxSet B k)) ∈ M := hs
  have hp := (ZFSet.IsTransitive.pair_mem hM hs').2
  exact ⟨hk,hs,(ZFSet.IsTransitive.pair_mem hM hp).1,(ZFSet.IsTransitive.pair_mem hM hp).2⟩


/-- Every raw truth entry lies in the actual omega/finite-assignment bound. -/
theorem rawSatisfactionSet_subset_bound (B C : ZFSet)
    (hC : ∀ g : ZFSet, g ∈ C ↔ ∃ w : List B, g = CodedCollapse.sequenceCode B w) :
    rawSatisfactionSet B ⊆ ZFSet.prod omega.value C := by
  intro z hz
  obtain ⟨k,hk⟩ := ZFSet.mem_iUnion.mp hz
  obtain ⟨⟨⟨c,w⟩,_⟩,rfl⟩ := ZFSet.mem_range.mp hk
  exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega c,_,(hC _).mpr ⟨w,rfl⟩,rfl⟩


/-- The bounded joint-state carrier uses internal powersets supplied later. -/
noncomputable def stateCarrier (PV PT : ZFSet) : ZFSet :=
  ZFSet.prod omega.value (ZFSet.prod PV PT)

/-- The fixed state operation as a formula with eleven parameters and two
operation arguments, as required by internal bounded natural recursion. -/
noncomputable def stateOperationFormula : membershipLanguage.Formula (Fin 11 ⊕ Fin 2) :=
  stateNextFormula (Sum.inl 0) (Sum.inl 1) (Sum.inl 2) (Sum.inl 3)
    (Sum.inl 4) (Sum.inl 5) (Sum.inl 6) (Sum.inl 7) (Sum.inl 8) (Sum.inl 9)
    (Sum.inl 10) (Sum.inr 0) (Sum.inr 1)

noncomputable def stateOperationParameters {M B C : ZFSet}
    (hM : M.IsTransitive) (hω : omega.value ∈ M)
    (hAdd : naturalBinaryGraph (· + ·) ∈ M) (hMul : naturalBinaryGraph (· * ·) ∈ M)
    (hB : B ∈ M) (hC : C ∈ M) (hU : ZFSet.prod omega.value C ∈ M) :
    Fin 11 → membershipSetStructure M :=
  ![⟨omega,hω⟩,⟨finiteOrdinal 0,hM _ hω (finiteOrdinal_mem_omega 0)⟩,
    ⟨⟨naturalBinaryGraph (· + ·)⟩,hAdd⟩,⟨⟨naturalBinaryGraph (· * ·)⟩,hMul⟩,
    ⟨finiteOrdinal 1,hM _ hω (finiteOrdinal_mem_omega 1)⟩,
    ⟨finiteOrdinal 2,hM _ hω (finiteOrdinal_mem_omega 2)⟩,
    ⟨finiteOrdinal 3,hM _ hω (finiteOrdinal_mem_omega 3)⟩,
    ⟨finiteOrdinal 4,hM _ hω (finiteOrdinal_mem_omega 4)⟩,
    ⟨⟨B⟩,hB⟩,⟨⟨C⟩,hC⟩,⟨⟨ZFSet.prod omega.value C⟩,hU⟩]


end TuringJump.Models.SetSatisfaction
