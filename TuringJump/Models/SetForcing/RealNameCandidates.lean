module

public import TuringJump.Models.SetForcing.PositiveRealNames

/-! A ground-model bound for positive checked-numeral names. The bound uses
the internal powerset; it does not assert retention of the ambient powerset. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet} [Preorder (CodedCondition P)]

omit [Preorder (CodedCondition P)] in
/-- Two unions of the checked omega contain each checked numeral name. -/
theorem checkedNumeralNames_subset_doubleUnion_checkOmega (top : CodedCondition P) :
    checkedNumeralNames top ⊆ ZFSet.sUnion (ZFSet.sUnion (codedCheck top.val omega.value)) := by
  intro sigma hsigma
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hsigma
  let s := codedCheck top.val (finiteOrdinal n).value
  have hentry : ZFSet.pair s top.val ∈ codedCheck top.val omega.value :=
    (pair_mem_codedCheck _ _ _ _).mpr ⟨(finiteOrdinal n).value,finiteOrdinal_mem_omega n,rfl,rfl⟩
  apply ZFSet.mem_sUnion.mpr
  refine ⟨({s} : ZFSet),?_,by rw [ZFSet.mem_singleton]⟩
  apply ZFSet.mem_sUnion.mpr
  refine ⟨ZFSet.pair s top.val,hentry,?_⟩
  simp only [ZFSet.pair,ZFSet.mem_pair,true_or]

/-- A bound constructed using only actual union and product operations. -/
noncomputable def internalRealNameBound (top : CodedCondition P) : ZFSet :=
  ZFSet.prod (ZFSet.sUnion (ZFSet.sUnion (codedCheck top.val omega.value))) P

/-- Every original positive normalization is a subset of this same bound. -/
theorem positiveRealName_subset_internalRealNameBound (top : CodedCondition P) (tau : ZFSet) :
    positiveRealName top tau ⊆ internalRealNameBound top := by
  intro p hp
  obtain ⟨n,q,rfl,_⟩ := (mem_positiveRealName top tau p).mp hp
  apply ZFSet.pair_mem_prod.mpr
  exact ⟨checkedNumeralNames_subset_doubleUnion_checkOmega top (ZFSet.mem_range_self n),q.mem⟩


end TuringJump.Models.SetForcing
