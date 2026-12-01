module

public import TuringJump.Models.Products.SharedFactorTripleForcing
public import TuringJump.Models.Products.SharedFactorTripleGeneric
public import TuringJump.Models.Products.SharedFactorBoundedIntersection

/-! Shared-left bounded intersection. The bound is an actual left name, so
its value may be new in that extension. Triple equality and its atomic
independence are derived, not assumed as a correctness property. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Actual triple truth and realized native name operations give intersection
over the same left filter, for arbitrary bounds new in that left extension. -/
theorem sharedFactor_intersection_of_atomicTruth
    {M : ZFSet} (hM : M.IsTransitive)
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)))
    (hTriple : AtomicTruth M F) (hPair : AtomicTruth M (leftFilter F))
    (hLift : ∀ sigma ∈ M, leftLiftName topQ sigma ∈ M)
    (hOuter : ∀ sigma ∈ M, outerLiftName topQ sigma ∈ M)
    (hPart : ∀ (p : CodedCondition P) (q : CodedCondition Q) (B sigma : ZFSet), B ∈ M → sigma ∈ M → sharedFactorPartName topQ p q B sigma ∈ M)
    (B : ZFSet) (hB : B ∈ M) (x : ZFSet)
    (hx1 : x ∈ codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (leftFilter F)})
    (hx2 : x ∈ codedExtension M {r | r ∈ genericFilterSet (ZFSet.prod P Q) (noncontiguousPairFilter F)})
    (hBound : x ⊆ codedNameEval {p | p ∈ genericFilterSet P (leftFilter (leftFilter F))} B) :
    x ∈ codedExtension M {p | p ∈ genericFilterSet P (leftFilter (leftFilter F))} := by
  obtain ⟨sigma,hSigma,hSigmaVal⟩ := (mem_codedExtension _ _ _).mp hx1
  obtain ⟨tau,hTau,hTauVal⟩ := (mem_codedExtension _ _ _).mp hx2
  have he : codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod (ZFSet.prod P Q) Q) F}
      (leftLiftName topQ sigma) =
      codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod (ZFSet.prod P Q) Q) F}
        (outerLiftName topQ tau) := by
    rw [codedNameEval_leftLiftName F topQ htopQ sigma,
      codedNameEval_outerLiftName F topQ htopQ tau,hSigmaVal,hTauVal]
  obtain ⟨r,hr,heq⟩ := ((hTriple _ (hLift sigma hSigma) _ (hOuter tau hTau)).2).mpr he
  let pq := (productConditionEquiv (ZFSet.prod P Q) Q r).1
  let r0 := (productConditionEquiv (ZFSet.prod P Q) Q r).2
  let p0 := (productConditionEquiv P Q pq).1
  let q0 := (productConditionEquiv P Q pq).2
  have hrCode : productCondition (productCondition p0 q0) r0 = r := by
    rw [show productCondition p0 q0 = pq from productCondition_equiv pq]
    exact productCondition_equiv r
  have hrF : productCondition (productCondition p0 q0) r0 ∈ F := hrCode.symm ▸ hr
  have hpqF : productCondition p0 q0 ∈ leftFilter F := ⟨r0,hrF⟩
  have hp0 : p0 ∈ leftFilter (leftFilter F) := ⟨q0,hpqF⟩
  have hq0 : q0 ∈ rightFilter (leftFilter F) := ⟨p0,hpqF⟩
  have hEq : ForcesEq (productCondition (productCondition p0 q0) r0)
      (leftLiftName topQ sigma) (outerLiftName topQ tau) := hrCode.symm ▸ heq
  have hEval := eval_sharedFactorPartName M (leftFilter F) hPair topQ htopQ p0 q0 hp0 hq0
    B sigma hSigma (fun rho hRho => hLift rho (codeSubname_mem_of_transitive hM hB
      (by obtain ⟨s,hs⟩ := hRho; exact ⟨s.val,hs⟩)))
    (fun rho _ p hp q hq => shared_mem_independent_of_triple_forcesEq topQ htopQ
      topQ htopQ p0 q0 r0 sigma tau hEq rho p hp q hq)
    (hSigmaVal.symm ▸ hBound)
  exact (mem_codedExtension _ _ _).mpr
    ⟨sharedFactorPartName topQ p0 q0 B sigma,hPart p0 q0 B sigma hB hSigma,
      hEval.trans hSigmaVal⟩

end TuringJump.Models.SetForcing
