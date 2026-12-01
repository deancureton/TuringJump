module

public import TuringJump.Models.Products.ProductNameDecision

/-! Bounded intersection for the actual coordinate extensions of one ground.
The concrete native bounded-separation closure remains an explicit realization
obligation; no intersection or ground representative is assumed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet.{0}} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- A bounded set in both actual coordinate extensions belongs to the same
original ground. Atomic truth suffices; no additional genericity is needed.
The native lift, check and forced-part closures must be realized in this M. -/
theorem bounded_codedExtension_intersection_mem
    (M : ZFSet) (hMc : {x : ZFSet | x ∈ M}.Countable) (hMt : M.IsTransitive)
    (hPM : ZFSet.prod P Q ∈ M)
    (hOM : forcingOrderTable (P := ZFSet.prod P Q) ∈ M)
    (topP : CodedCondition P) (htopP : ∀ p : CodedCondition P, p ≤ topP)
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hproductTruth : AtomicTruth M F)
    (hleftTruth : AtomicTruth M (leftFilter F))
    (hleftLift : ∀ sigma ∈ M, leftLiftName topQ sigma ∈ M)
    (hrightLift : ∀ tau ∈ M, rightLiftName topP tau ∈ M)
    (hcheck : ∀ x ∈ M, codedCheck topP.val x ∈ M)
    (hpart : ∀ (p : CodedCondition P) sigma D, sigma ∈ M → D ∈ M →
      forcedNamePart topP p sigma D ∈ M)
    (X D : ZFSet) (hD : D ∈ M) (hXD : X ⊆ D)
    (hXL : X ∈ codedExtension M {p | p ∈ genericFilterSet P (leftFilter F)})
    (hXR : X ∈ codedExtension M {q | q ∈ genericFilterSet Q (rightFilter F)}) :
    X ∈ M := by
  obtain ⟨sigma,hsigma,hsigmaX⟩ := (mem_codedExtension _ _ _).mp hXL
  obtain ⟨tau,htau,htauX⟩ := (mem_codedExtension _ _ _).mp hXR
  have heval :
      codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F}
        (leftLiftName topQ sigma) =
      codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F}
        (rightLiftName topP tau) := by
    rw [codedNameEval_leftLiftName F topQ htopQ,
      codedNameEval_rightLiftName F topP htopP,hsigmaX,htauX]
  obtain ⟨r,hr,he⟩ := ((hproductTruth _ (hleftLift sigma hsigma)
    _ (hrightLift tau htau)).2).mpr heval
  let p := (productConditionEquiv P Q r).1
  let q := (productConditionEquiv P Q r).2
  have hpq : productCondition p q = r := productCondition_equiv r
  have hp : p ∈ leftFilter F :=
    ((productCondition_mem_iff F p q).mp (hpq.symm ▸ hr)).1
  have he' : ForcesEq (productCondition p q) (leftLiftName topQ sigma)
      (rightLiftName topP tau) := hpq.symm ▸ he
  have hbits := checked_mem_decisions_of_product_forcesEq M hMc hMt hPM hOM
    topP htopP topQ htopQ p q sigma tau he'
  have hpartEq := forcedNamePart_eq_eval_part M (leftFilter F) hleftTruth
    topP htopP p hp sigma D hsigma
    (fun x hx => hcheck x (hMt.mem_trans hx hD)) (fun x _ => (hbits x).1)
  have hbound : D.sep (fun x => x ∈ X) = X := by
    apply ZFSet.ext
    intro x
    simp only [ZFSet.mem_sep]
    exact ⟨And.right,fun hx => ⟨hXD hx,hx⟩⟩
  rw [hsigmaX,hbound] at hpartEq
  exact hpartEq ▸ hpart p sigma D hsigma hD

end TuringJump.Models.SetForcing
