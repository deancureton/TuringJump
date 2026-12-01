module

public import TuringJump.Models.SetForcing.CountableGeneric
public import TuringJump.Models.Membership.Products

/-! Concrete bounds for the children and condition-labelled entries of a name. -/
@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

def nameChildBound (sigma : ZFSet) : ZFSet := ZFSet.sUnion (ZFSet.sUnion sigma)

theorem mem_nameChildBound_of_pair_mem {sigma rho r : ZFSet}
    (h : ZFSet.pair rho r ∈ sigma) : rho ∈ nameChildBound sigma := by
  apply ZFSet.mem_sUnion.mpr
  refine ⟨{rho}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair rho r, h, ?_⟩, by simp⟩
  simp [ZFSet.pair]


theorem nameChildBound_mem {M sigma : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hs : sigma ∈ M) :
    nameChildBound sigma ∈ M :=
  transitiveModel_sUnion_mem hM ht (transitiveModel_sUnion_mem hM ht hs)


end TuringJump.Models.CodedCohen
