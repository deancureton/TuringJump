module

public import TuringJump.Models.Products.ProductNameLiftCollapse
public import TuringJump.Models.Products.ProductAtomicForcing
public import TuringJump.Models.SetForcing.Equivariance

/-! Actual permutation of three product coordinates, on all raw labels.
The third-coordinate lift shares the original first-name coordinate exactly. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing

/-- Swap the last two coordinates of an arbitrary nested pair label. Other raw
labels stay fixed. This includes labels outside any particular forcing set. -/
noncomputable def tripleSwapLabel (z : ZFSet) : ZFSet := by
  classical
  exact if ∃ a b c, ZFSet.pair (ZFSet.pair a b) c = z then
    let t := CodedCohen.decodeNamePair z
    let ab := CodedCohen.decodeNamePair t.1
    ZFSet.pair (ZFSet.pair ab.1 t.2) ab.2
  else z

@[simp] theorem tripleSwapLabel_pair (a b c : ZFSet) :
    tripleSwapLabel (ZFSet.pair (ZFSet.pair a b) c) =
      ZFSet.pair (ZFSet.pair a c) b := by
  have h : ∃ x y z, ZFSet.pair (ZFSet.pair x y) z = ZFSet.pair (ZFSet.pair a b) c := ⟨a,b,c,rfl⟩
  simp only [tripleSwapLabel,ite_eq_left h,CodedCohen.decodeNamePair_pair]

theorem tripleSwapLabel_involutive : Function.Involutive tripleSwapLabel := by
  intro z
  by_cases hz : ∃ a b c, ZFSet.pair (ZFSet.pair a b) c = z
  · obtain ⟨a,b,c,rfl⟩ := hz
    simp only [tripleSwapLabel_pair]
  · have he : tripleSwapLabel z = z := by simp only [tripleSwapLabel,ite_eq_right hz]
    rw [he,he]

noncomputable def tripleSwapLabelEquiv : ZFSet ≃ ZFSet where
  toFun := tripleSwapLabel
  invFun := tripleSwapLabel
  left_inv := tripleSwapLabel_involutive
  right_inv := tripleSwapLabel_involutive

variable {P Q R : ZFSet} [Preorder (CodedCondition P)]
  [Preorder (CodedCondition Q)] [Preorder (CodedCondition R)]

noncomputable def tripleSwapCondition
    (x : CodedCondition (ZFSet.prod (ZFSet.prod P Q) R)) :
    CodedCondition (ZFSet.prod (ZFSet.prod P R) Q) :=
  let t := productConditionEquiv (ZFSet.prod P Q) R x
  let pq := productConditionEquiv P Q t.1
  productCondition (productCondition pq.1 t.2) pq.2

omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] [Preorder (CodedCondition R)] in
@[simp] theorem tripleSwapCondition_product
    (p : CodedCondition P) (q : CodedCondition Q) (r : CodedCondition R) :
    tripleSwapCondition (productCondition (productCondition p q) r) =
      productCondition (productCondition p r) q := by
  simp only [tripleSwapCondition,productConditionEquiv_productCondition]

/-- The actual order isomorphism ((P,Q),R) to ((P,R),Q). -/
noncomputable def tripleSwapOrderIso :
    CodedCondition (ZFSet.prod (ZFSet.prod P Q) R) ≃o
      CodedCondition (ZFSet.prod (ZFSet.prod P R) Q) where
  toFun := tripleSwapCondition
  invFun := tripleSwapCondition
  left_inv x := by
    obtain ⟨p,hp,q,hq,he⟩ := ZFSet.mem_prod.mp x.mem
    obtain ⟨a,ha,b,hb,hab⟩ := ZFSet.mem_prod.mp hp
    have hx : x = productCondition (productCondition (⟨a,ha⟩ : CodedCondition P)
        (⟨b,hb⟩ : CodedCondition Q)) (⟨q,hq⟩ : CodedCondition R) :=
      CodedCondition.ext (he.trans (congrArg (fun z => ZFSet.pair z q) hab))
    rw [hx,tripleSwapCondition_product,tripleSwapCondition_product]
  right_inv x := by
    obtain ⟨p,hp,q,hq,he⟩ := ZFSet.mem_prod.mp x.mem
    obtain ⟨a,ha,b,hb,hab⟩ := ZFSet.mem_prod.mp hp
    have hx : x = productCondition (productCondition (⟨a,ha⟩ : CodedCondition P)
        (⟨b,hb⟩ : CodedCondition R)) (⟨q,hq⟩ : CodedCondition Q) :=
      CodedCondition.ext (he.trans (congrArg (fun z => ZFSet.pair z q) hab))
    rw [hx,tripleSwapCondition_product,tripleSwapCondition_product]
  map_rel_iff' := by
    intro x y
    change tripleSwapCondition x ≤ tripleSwapCondition y ↔ x ≤ y
    unfold tripleSwapCondition
    rw [productCondition_le_iff,productCondition_le_iff,product_le_iff x y,
      product_le_iff (productConditionEquiv (ZFSet.prod P Q) R x).1
        (productConditionEquiv (ZFSet.prod P Q) R y).1]
    tauto

@[simp] theorem tripleSwapOrderIso_product
    (p : CodedCondition P) (q : CodedCondition Q) (r : CodedCondition R) :
    tripleSwapOrderIso (productCondition (productCondition p q) r) =
      productCondition (productCondition p r) q := tripleSwapCondition_product p q r

theorem tripleSwapLabel_condition (x : CodedCondition (ZFSet.prod (ZFSet.prod P Q) R)) :
    tripleSwapLabelEquiv x.val = (tripleSwapOrderIso x).val := by
  have hx := productCondition_equiv x
  have hpx := productCondition_equiv (productConditionEquiv (ZFSet.prod P Q) R x).1
  rw [← hx,← hpx]
  rw [tripleSwapOrderIso_product]
  exact tripleSwapLabel_pair _ _ _

/-- Lift a (P,R)-name into ((P,Q),R), by the actual raw triple permutation. -/
noncomputable def outerLiftName (topQ : CodedCondition Q) (tau : ZFSet) : ZFSet :=
  relabelName tripleSwapLabel (leftLiftName topQ tau)

omit [Preorder (CodedCondition Q)] [Preorder (CodedCondition R)] in
/-- Both coordinate presentations have literally the same shared left child,
for every raw original rho, not merely checked ground objects. -/
theorem relabelName_shared_leftLift (topQ : CodedCondition Q) (topR : CodedCondition R)
    (rho : ZFSet) :
    relabelName tripleSwapLabel (leftLiftName topR (leftLiftName topQ rho)) =
      leftLiftName topQ (leftLiftName topR rho) := by
  simp only [leftLiftName,relabelName_comp]
  congr 1
  funext p
  exact tripleSwapLabel_pair p topQ.val topR.val

omit [Preorder (CodedCondition Q)] in
@[simp] theorem relabelName_outerLiftName (topQ : CodedCondition Q) (tau : ZFSet) :
    relabelName tripleSwapLabel (outerLiftName topQ tau) = leftLiftName topQ tau := by
  exact relabelName_leftInverse tripleSwapLabel tripleSwapLabel tripleSwapLabel_involutive _

omit [Preorder (CodedCondition Q)] [Preorder (CodedCondition R)] in
/-- The noncontiguous lift agrees exactly with the shared first-coordinate
name, including every original raw child and malformed entry. -/
@[simp] theorem outerLiftName_leftLiftName (topQ : CodedCondition Q)
    (topR : CodedCondition R) (rho : ZFSet) :
    outerLiftName topQ (leftLiftName topR rho) =
      leftLiftName topR (leftLiftName topQ rho) :=
  relabelName_shared_leftLift topR topQ rho

/-- Actual atomic factorization through the noncontiguous (P,R) coordinates. -/
theorem forcesMem_outerLift_iff (topQ : CodedCondition Q)
    (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (p : CodedCondition P) (q : CodedCondition Q) (r : CodedCondition R)
    (sigma tau : ZFSet) :
    ForcesMem (productCondition (productCondition p q) r)
      (outerLiftName topQ sigma) (outerLiftName topQ tau) ↔
      ForcesMem (productCondition p r) sigma tau := by
  have h := (atomicForcing_relabelName tripleSwapOrderIso tripleSwapLabelEquiv
    tripleSwapLabel_condition (outerLiftName topQ sigma) (outerLiftName topQ tau)).1
      (productCondition (productCondition p q) r)
  simp only [tripleSwapOrderIso_product,show (tripleSwapLabelEquiv : ZFSet → ZFSet) =
    tripleSwapLabel from rfl,relabelName_outerLiftName] at h
  exact h.symm.trans (forcesMem_leftLift_iff topQ htopQ (productCondition p r) q sigma tau)

end TuringJump.Models.SetForcing
