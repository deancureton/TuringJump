module

public import TuringJump.Models.SetForcing.ProductGeneric
public import TuringJump.Models.Products.ProductNameEval
public import TuringJump.Models.SetForcing.ModelLogicalTruth

/-! The constant right factor over the actual evaluated left extension.
The cross requirement includes a permanent negative branch, so it is dense
for every raw name, without any density or well-formedness hypothesis. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- The positive branch of the cross requirement. -/
def ConstantCrossPositive (top : CodedCondition P) (τ : ZFSet)
    (r : CodedCondition (ZFSet.prod P Q)) : Prop :=
  ForcesMem (productConditionEquiv P Q r).1
    (codedCheck top.val (productConditionEquiv P Q r).2.val) τ

/-- A deciding requirement for membership in an arbitrary left name. -/
noncomputable def constantCrossDense (top : CodedCondition P) (τ : ZFSet) : ZFSet :=
  (ZFSet.prod P Q).sep (fun x => ∃ r : CodedCondition (ZFSet.prod P Q), r.val = x ∧
    (ConstantCrossPositive top τ r ∨
      ¬ ∃ s : CodedCondition (ZFSet.prod P Q), s ≤ r ∧ ConstantCrossPositive top τ s))

theorem mem_constantCrossDense (top : CodedCondition P) (τ : ZFSet)
    (r : CodedCondition (ZFSet.prod P Q)) :
    r.val ∈ constantCrossDense (Q := Q) top τ ↔ ConstantCrossPositive top τ r ∨
      ¬ ∃ s : CodedCondition (ZFSet.prod P Q), s ≤ r ∧ ConstantCrossPositive top τ s := by
  rw [constantCrossDense, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,s,hs,h⟩
    exact (CodedCondition.ext hs : s = r) ▸ h
  · exact fun h => ⟨r.mem,r,rfl,h⟩

theorem constantCrossDense_dense (top : CodedCondition P) (τ : ZFSet) :
    CodedDense (ZFSet.prod P Q) (constantCrossDense (Q := Q) top τ) := by
  classical
  intro r
  by_cases h : ∃ s : CodedCondition (ZFSet.prod P Q), s ≤ r ∧ ConstantCrossPositive top τ s
  · obtain ⟨s,hs,hpos⟩ := h
    exact ⟨s,hs,(mem_constantCrossDense top τ s).mpr (Or.inl hpos)⟩
  · exact ⟨r,le_rfl,(mem_constantCrossDense top τ r).mpr (Or.inr h)⟩


end TuringJump.Models.SetForcing
