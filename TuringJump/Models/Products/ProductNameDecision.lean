module

public import TuringJump.Models.Products.ProductAtomicForcing
public import TuringJump.Models.SetForcing.Congruence

/-! Decisions of original checked membership from actual product equality.
The original countable transitive container is explicit. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- Atomic membership substitution for arbitrary original raw names. -/
theorem forcesMem_congr_right_of_forcesEq
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : P ∈ A) (hOA : forcingOrderTable (P := P) ∈ A)
    (p : CodedCondition P) (rho sigma tau : ZFSet) (he : ForcesEq p sigma tau) :
    ForcesMem p rho sigma ↔ ForcesMem p rho tau := by
  exact forces_congr_iff_of_forcesEq A hAc hAt hPA hOA p
    (.mem (0 : Fin 2) 1) ![rho,sigma] ![rho,tau]
    (by intro i; fin_cases i; exact forcesEq_refl p rho; exact he)

variable {Q : ZFSet.{0}} [Preorder (CodedCondition Q)]

/-- Equal actual product names give the same original checked membership bit
in both coordinates, for every original set, without ground-name restrictions. -/
theorem checked_mem_iff_of_product_forcesEq
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : ZFSet.prod P Q ∈ A)
    (hOA : forcingOrderTable (P := ZFSet.prod P Q) ∈ A)
    (topP : CodedCondition P) (htopP : ∀ r : CodedCondition P, r ≤ topP)
    (topQ : CodedCondition Q) (htopQ : ∀ r : CodedCondition Q, r ≤ topQ)
    (p : CodedCondition P) (q : CodedCondition Q) (sigma tau x : ZFSet)
    (he : ForcesEq (productCondition p q) (leftLiftName topQ sigma)
      (rightLiftName topP tau)) :
    ForcesMem p (codedCheck topP.val x) sigma ↔
      ForcesMem q (codedCheck topQ.val x) tau := by
  have hL := forcesMem_leftLift_iff topQ htopQ p q (codedCheck topP.val x) sigma
  have hR := forcesMem_rightLift_iff topP htopP p q (codedCheck topQ.val x) tau
  rw [leftLiftName_codedCheck] at hL
  rw [rightLiftName_codedCheck] at hR
  exact hL.symm.trans ((forcesMem_congr_right_of_forcesEq A hAc hAt hPA hOA
    (productCondition p q) (codedCheck (ZFSet.pair topP.val topQ.val) x)
    (leftLiftName topQ sigma) (rightLiftName topP tau) he).trans hR)

/-- Product equality decides every original checked membership at the original
coordinate conditions. Neither an intersection theorem nor a graph decision
property is assumed. -/
theorem checked_mem_decisions_of_product_forcesEq
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : ZFSet.prod P Q ∈ A)
    (hOA : forcingOrderTable (P := ZFSet.prod P Q) ∈ A)
    (topP : CodedCondition P) (htopP : ∀ r : CodedCondition P, r ≤ topP)
    (topQ : CodedCondition Q) (htopQ : ∀ r : CodedCondition Q, r ≤ topQ)
    (p : CodedCondition P) (q : CodedCondition Q) (sigma tau : ZFSet)
    (he : ForcesEq (productCondition p q) (leftLiftName topQ sigma)
      (rightLiftName topP tau)) (x : ZFSet) :
    (ForcesMem p (codedCheck topP.val x) sigma ∨
      NoForcesMem p (codedCheck topP.val x) sigma) ∧
    (ForcesMem q (codedCheck topQ.val x) tau ∨
      NoForcesMem q (codedCheck topQ.val x) tau) := by
  classical
  have hagree := checked_mem_iff_of_product_forcesEq A hAc hAt hPA hOA
    topP htopP topQ htopQ p q sigma tau x he
  constructor
  · by_cases h : ∃ r, r ≤ p ∧ ForcesMem r (codedCheck topP.val x) sigma
    · obtain ⟨r,hr,hm⟩ := h
      have he' := forcesEq_mono
        ((productCondition_le_iff r p q q).mpr ⟨hr,le_rfl⟩) he
      have hq := (checked_mem_iff_of_product_forcesEq A hAc hAt hPA hOA
        topP htopP topQ htopQ r q sigma tau x he').mp hm
      exact Or.inl (hagree.mpr hq)
    · exact Or.inr ((noForcesMem_iff _ _ _).mpr (by
        intro r hr hm; exact h ⟨r,hr,hm⟩))
  · by_cases h : ∃ r, r ≤ q ∧ ForcesMem r (codedCheck topQ.val x) tau
    · obtain ⟨r,hr,hm⟩ := h
      have he' := forcesEq_mono
        ((productCondition_le_iff p p r q).mpr ⟨le_rfl,hr⟩) he
      have hp := (checked_mem_iff_of_product_forcesEq A hAc hAt hPA hOA
        topP htopP topQ htopQ p r sigma tau x he').mpr hm
      exact Or.inl (hagree.mp hp)
    · exact Or.inr ((noForcesMem_iff _ _ _).mpr (by
        intro r hr hm; exact h ⟨r,hr,hm⟩))

/-- The actual bounded set of positively forced original membership bits. -/
noncomputable def forcedNamePart (top : CodedCondition P)
    (p : CodedCondition P) (sigma D : ZFSet) : ZFSet :=
  D.sep (fun x => ForcesMem p (codedCheck top.val x) sigma)


/-- Once a condition decides every bounded old bit, ordinary atomic truth
identifies the actual bounded set with the corresponding name valuation.
No membership of this separated set in a ground model is asserted here. -/
theorem forcedNamePart_eq_eval_part
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (htruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : ∀ r : CodedCondition P, r ≤ top)
    (p : CodedCondition P) (hp : p ∈ F) (sigma D : ZFSet) (hsigma : sigma ∈ M)
    (hcheck : ∀ x ∈ D, codedCheck top.val x ∈ M)
    (hdecision : ∀ x ∈ D, ForcesMem p (codedCheck top.val x) sigma ∨
      NoForcesMem p (codedCheck top.val x) sigma) :
    forcedNamePart top p sigma D =
      D.sep (fun x => x ∈ codedNameEval {r | r ∈ genericFilterSet P F} sigma) := by
  have ht : top.val ∈ genericFilterSet P F := by
    obtain ⟨r,hr⟩ := F.nonempty
    exact (filterCode_mem_iff F top).mpr (Order.PFilter.mem_of_le (htop r) hr)
  apply ZFSet.ext
  intro x
  simp only [forcedNamePart, ZFSet.mem_sep]
  constructor
  · rintro ⟨hx,hpos⟩
    refine ⟨hx,?_⟩
    have hv := ((htruth _ (hcheck x hx) _ hsigma).1).mp ⟨p,hp,hpos⟩
    rwa [codedNameEval_codedCheck {r | r ∈ genericFilterSet P F} top.val ht] at hv
  · rintro ⟨hx,hmem⟩
    refine ⟨hx,?_⟩
    rcases hdecision x hx with hpos | hneg
    · exact hpos
    · have hv : codedNameEval {r | r ∈ genericFilterSet P F} (codedCheck top.val x) ∈
          codedNameEval {r | r ∈ genericFilterSet P F} sigma := by
        rwa [codedNameEval_codedCheck {r | r ∈ genericFilterSet P F} top.val ht]
      obtain ⟨q,hq,hqpos⟩ := ((htruth _ (hcheck x hx) _ hsigma).1).mpr hv
      obtain ⟨r,_,hrp,hrq⟩ := F.directed p hp q hq
      exact False.elim (((noForcesMem_iff _ _ _).mp hneg) r hrp (forcesMem_mono hrq hqpos))

end TuringJump.Models.SetForcing
