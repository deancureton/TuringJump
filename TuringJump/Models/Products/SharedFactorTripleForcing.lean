module

public import TuringJump.Models.Products.TripleProductNameLift
public import TuringJump.Models.SetForcing.DirectCongruence

/-! Equality in an actual triple product makes the shared-factor membership
bits independent of the second coordinate. The tested child is an arbitrary
original P-name, not a checked original set. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q R : ZFSet} [Preorder (CodedCondition P)]
  [Preorder (CodedCondition Q)] [Preorder (CodedCondition R)]

/-- Product-equal names give the same atomic bit for every genuine or arbitrary
shared-left child. No model membership, countability or ground-child premise. -/
theorem shared_mem_iff_of_triple_forcesEq
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (topR : CodedCondition R) (htopR : ∀ r : CodedCondition R, r ≤ topR)
    (p : CodedCondition P) (q : CodedCondition Q) (r : CodedCondition R)
    (sigma tau rho : ZFSet)
    (he : ForcesEq (productCondition (productCondition p q) r)
      (leftLiftName topR sigma) (outerLiftName topQ tau)) :
    ForcesMem (productCondition p q) (leftLiftName topQ rho) sigma ↔
      ForcesMem (productCondition p r) (leftLiftName topR rho) tau := by
  have hL := forcesMem_leftLift_iff topR htopR (productCondition p q) r
    (leftLiftName topQ rho) sigma
  have hSub := forcesMem_congr_iff_direct
    (forcesEq_refl (productCondition (productCondition p q) r)
      (leftLiftName topR (leftLiftName topQ rho))) he
  have hR := forcesMem_outerLift_iff topQ htopQ p q r (leftLiftName topR rho) tau
  rw [outerLiftName_leftLiftName] at hR
  exact hL.symm.trans (hSub.trans hR)

/-- Actual triple equality discharges the right-coordinate independence needed
by `eval_sharedFactorPartName`. The quantified rho may evaluate to a new set in
the shared P extension. The second name lives on the noncontiguous (P,R)
coordinates via the constructed raw triple permutation. -/
theorem shared_mem_independent_of_triple_forcesEq
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (topR : CodedCondition R) (htopR : ∀ r : CodedCondition R, r ≤ topR)
    (p0 : CodedCondition P) (q0 : CodedCondition Q) (r0 : CodedCondition R)
    (sigma tau : ZFSet)
    (he : ForcesEq (productCondition (productCondition p0 q0) r0)
      (leftLiftName topR sigma) (outerLiftName topQ tau))
    (rho : ZFSet) (p : CodedCondition P) (hp : p ≤ p0)
    (q : CodedCondition Q) (hq : q ≤ q0) :
    ForcesMem (productCondition p q) (leftLiftName topQ rho) sigma ↔
      ForcesMem (productCondition p q0) (leftLiftName topQ rho) sigma := by
  have heq : ForcesEq (productCondition (productCondition p q) r0)
      (leftLiftName topR sigma) (outerLiftName topQ tau) :=
    forcesEq_mono ((productCondition_le_iff _ _ _ _).mpr
      ⟨(productCondition_le_iff _ _ _ _).mpr ⟨hp,hq⟩,le_rfl⟩) he
  have he0 : ForcesEq (productCondition (productCondition p q0) r0)
      (leftLiftName topR sigma) (outerLiftName topQ tau) :=
    forcesEq_mono ((productCondition_le_iff _ _ _ _).mpr
      ⟨(productCondition_le_iff _ _ _ _).mpr ⟨hp,le_rfl⟩,le_rfl⟩) he
  exact (shared_mem_iff_of_triple_forcesEq topQ htopQ topR htopR p q r0
    sigma tau rho heq).trans
      (shared_mem_iff_of_triple_forcesEq topQ htopQ topR htopR p q0 r0
        sigma tau rho he0).symm

end TuringJump.Models.SetForcing
