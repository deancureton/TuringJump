module

public import TuringJump.Models.MovingForcing.CommonGround
public import TuringJump.Models.SetForcing.CodePreservingDiagram
public import TuringJump.Models.Products.SharedFactorPartNameCollapse
public import TuringJump.Models.Products.TripleProductNameLiftCollapse
public import TuringJump.Models.Products.SharedFactorTripleIntersection

/-! Products of code-preserving order isomorphisms, with their action
on condition values. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
set_option backward.isDefEq.respectTransparency false

noncomputable def productCodePreservingOrderIso
    {P Q R : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    [Preorder (CodedCondition R)] (e : CodedCondition P ≃o CodedCondition Q) :
    CodedCondition (ZFSet.prod P R) ≃o CodedCondition (ZFSet.prod Q R) :=
  { ((productConditionEquiv P R).trans
      (Equiv.prodCongr e.toEquiv (Equiv.refl _))).trans
      (productConditionEquiv Q R).symm with
    map_rel_iff' := by
      intro a b
      simp [product_le_iff] }

theorem productCodePreservingOrderIso_val
    {P Q R : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    [Preorder (CodedCondition R)] (e : CodedCondition P ≃o CodedCondition Q)
    (he : ∀ p, (e p).val = p.val) (r : CodedCondition (ZFSet.prod P R)) :
    (productCodePreservingOrderIso (R := R) e r).val = r.val := by
  have hact : productCodePreservingOrderIso (R := R) e r =
      productCondition (e ((productConditionEquiv P R r).1))
        (productConditionEquiv P R r).2 := rfl
  rw [hact,productCondition_val,he]
  exact congrArg CodedCondition.val (productCondition_equiv r)


end TuringJump.Models.SetForcing
