module

public import TuringJump.Models.Moving.CollapseGroundTransport
public import TuringJump.Models.Moving.ProductForcing

/-! Exact code-preserving identification of the moved original product of
collapse forcings with the independently defined canonical native product. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder

namespace SetForcing
variable {P Q P' Q' : ZFSet}
    [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    [Preorder (CodedCondition P')] [Preorder (CodedCondition Q')]

/-- Actual coded products transport coordinate order isomorphisms. -/
noncomputable def productOrderIso (eP : CodedCondition P ≃o CodedCondition P')
    (eQ : CodedCondition Q ≃o CodedCondition Q') :
    CodedCondition (ZFSet.prod P Q) ≃o CodedCondition (ZFSet.prod P' Q') := by
  let first : CodedCondition (ZFSet.prod P Q) ≃o (CodedCondition P × CodedCondition Q) :=
    { productConditionEquiv P Q with map_rel_iff' := by intro p q; exact Iff.rfl }
  let middle : (CodedCondition P × CodedCondition Q) ≃o (CodedCondition P' × CodedCondition Q') :=
    { Equiv.prodCongr eP.toEquiv eQ.toEquiv with
      map_rel_iff' := by intro p q; exact and_congr eP.map_rel_iff eQ.map_rel_iff }
  let last : (CodedCondition P' × CodedCondition Q') ≃o CodedCondition (ZFSet.prod P' Q') :=
    { (productConditionEquiv P' Q').symm with
      map_rel_iff' := by intro p q; exact productCondition_le_iff _ _ _ _ }
  exact (first.trans middle).trans last

@[simp] theorem productOrderIso_pair (eP : CodedCondition P ≃o CodedCondition P')
    (eQ : CodedCondition Q ≃o CodedCondition Q') (p : CodedCondition P) (q : CodedCondition Q) :
    productOrderIso eP eQ (productCondition p q) = productCondition (eP p) (eQ q) := by
  change productCondition (eP (productConditionEquiv P Q (productCondition p q)).1)
    (eQ (productConditionEquiv P Q (productCondition p q)).2) = _
  rw [productConditionEquiv_productCondition]

/-- When both coordinate maps preserve raw codes, so does the actual product map. -/
theorem productOrderIso_val (eP : CodedCondition P ≃o CodedCondition P')
    (eQ : CodedCondition Q ≃o CodedCondition Q')
    (hP : ∀ p, (eP p).val = p.val) (hQ : ∀ q, (eQ q).val = q.val)
    (r : CodedCondition (ZFSet.prod P Q)) : (productOrderIso eP eQ r).val = r.val := by
  obtain ⟨⟨p,q⟩,rfl⟩ := (productConditionEquiv P Q).symm.surjective r
  change (productOrderIso eP eQ (productCondition p q)).val = (productCondition p q).val
  rw [productOrderIso_pair,productCondition_val,productCondition_val,hP,hQ]

end SetForcing

/-- The actual moved original product is order-isomorphic to the canonical
product of collapse forcing on the actual collapsed old domain. -/
noncomputable def movingCollapseProductNativeOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value)
    (hProd : SetUniverse.mk (ZFSet.prod P.val.value P.val.value) ∈ S) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e (hullProductElement P P hProd)
    CodedCondition (collapseElement e (hullProductElement P P hProd)) ≃o
      CodedCondition (ZFSet.prod
        (CodedCollapse.collapseConditionSet (collapseElement e D))
        (CodedCollapse.collapseConditionSet (collapseElement e D))) := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  let := movingConditionPreorder e P
  let := movingConditionPreorder e (hullProductElement P P hProd)
  exact (movingProductOrderIso e P P hProd).trans
    (SetForcing.productOrderIso (movingCollapseNativeOrderIso e hn hw D P hP)
      (movingCollapseNativeOrderIso e hn hw D P hP))

/-- All raw original moved condition codes are preserved exactly. -/
@[simp] theorem movingCollapseProductNativeOrderIso_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value)
    (hProd : SetUniverse.mk (ZFSet.prod P.val.value P.val.value) ∈ S) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e (hullProductElement P P hProd)
    ∀ r, (movingCollapseProductNativeOrderIso e hn hw D P hP hProd r).val = r.val := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  let := movingConditionPreorder e P
  let := movingConditionPreorder e (hullProductElement P P hProd)
  intro r
  exact (SetForcing.productOrderIso_val (movingCollapseNativeOrderIso e hn hw D P hP)
    (movingCollapseNativeOrderIso e hn hw D P hP)
    (movingCollapseNativeOrderIso_val e hn hw D P hP)
    (movingCollapseNativeOrderIso_val e hn hw D P hP)
    (movingProductOrderIso e P P hProd r)).trans (movingProductOrderIso_val e P P hProd r)

/-- The retained original empty condition is identified with the actual canonical
empty condition by the native code-preserving factor isomorphism. -/
@[simp] theorem movingCollapseNativeOrderIso_empty
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e P
    movingCollapseNativeOrderIso e hn hw D P hP
      (movingConditionEquiv e P (hullCollapseEmptyCondition hn D P hP)) =
        CodedCollapse.wordEquiv (collapseElement e D) [] := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  let := movingConditionPreorder e P
  apply CodedCondition.ext
  rw [movingCollapseNativeOrderIso_val,movingConditionEquiv_val]
  exact congrArg CodedCondition.val (movingCollapseConditionEquiv_empty e hn hw D P hP)


end TuringJump.Models
