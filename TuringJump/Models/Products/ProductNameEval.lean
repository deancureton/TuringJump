module

public import TuringJump.Models.SetForcing.Product
public import TuringJump.Models.ForcingNames.RelabelEval

/-! Exact all-code valuation under label preimages and product-coordinate lifts.
No iteration, genericity, or intersection assertion is made. -/

@[expose] public section
namespace TuringJump.Models

universe u

/-- Arbitrary label preimages give exact valuation transport. Neither
injectivity nor well-formedness of the original name is required. -/
theorem codedNameEval_relabelName_preimage (l : ZFSet.{u} → ZFSet.{u})
    (H : Set ZFSet.{u}) (sigma : ZFSet.{u}) :
    codedNameEval H (relabelName l sigma) = codedNameEval (l ⁻¹' H) sigma := by
  induction sigma using codeSubname_wf.induction with
  | h sigma ih =>
    apply ZFSet.ext
    intro x
    rw [mem_codedNameEval,mem_codedNameEval]
    constructor
    · rintro ⟨tau,q,hm,hq,he⟩
      obtain ⟨rho,p,hp,hrho,hlp⟩ := (mem_pair_relabelName l sigma tau q).mp hm
      refine ⟨rho,p,hp,?_,?_⟩
      · change l p ∈ H
        exact hlp.symm ▸ hq
      · rw [← hrho,ih rho ⟨p,hp⟩] at he
        exact he
    · rintro ⟨rho,p,hp,hG,he⟩
      refine ⟨relabelName l rho,l p,
        (mem_pair_relabelName l sigma _ _).mpr ⟨rho,p,hp,rfl,rfl⟩,hG,?_⟩
      rw [ih rho ⟨p,hp⟩]
      exact he

namespace SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Exact arbitrary-label membership in the original product-filter code. -/
theorem pair_mem_genericFilterSet_product
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) (p q : ZFSet) :
    ZFSet.pair p q ∈ genericFilterSet (ZFSet.prod P Q) F ↔
      p ∈ genericFilterSet P (leftFilter F) ∧ q ∈ genericFilterSet Q (rightFilter F) := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := (mem_genericFilterSet _ F _).mp h
    obtain ⟨a,ha,b,hb,hab⟩ := ZFSet.mem_prod.mp r.mem
    obtain ⟨hap,hbq⟩ := ZFSet.pair_inj.mp (hab.symm.trans he)
    subst p
    subst q
    have hrpair : productCondition (⟨a,ha⟩ : CodedCondition P) (⟨b,hb⟩ : CodedCondition Q) = r :=
      CodedCondition.ext hab.symm
    rw [← hrpair] at hr
    obtain ⟨hl,hr⟩ := (productCondition_mem_iff F _ _).mp hr
    exact ⟨(mem_genericFilterSet _ _ _).mpr ⟨⟨a,ha⟩,hl,rfl⟩,
      (mem_genericFilterSet _ _ _).mpr ⟨⟨b,hb⟩,hr,rfl⟩⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨pp,hpp,hepp⟩ := (mem_genericFilterSet P (leftFilter F) p).mp hp
    obtain ⟨qq,hqq,heqq⟩ := (mem_genericFilterSet Q (rightFilter F) q).mp hq
    subst p
    subst q
    exact (mem_genericFilterSet _ F _).mpr
      ⟨productCondition pp qq,(productCondition_mem_iff F pp qq).mpr ⟨hpp,hqq⟩,rfl⟩

noncomputable def leftLiftName (topQ : CodedCondition Q) (sigma : ZFSet) : ZFSet :=
  relabelName (fun p => ZFSet.pair p topQ.val) sigma

noncomputable def rightLiftName (topP : CodedCondition P) (sigma : ZFSet) : ZFSet :=
  relabelName (fun q => ZFSet.pair topP.val q) sigma

/-- Any original greatest right condition belongs to the actual right filter. -/
theorem right_top_mem (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ) :
    topQ ∈ rightFilter F := by
  obtain ⟨q,hq⟩ := (rightFilter F).nonempty
  exact Order.PFilter.mem_of_le (htopQ q) hq

/-- Any original greatest left condition belongs to the actual left filter. -/
theorem left_top_mem (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (topP : CodedCondition P) (htopP : ∀ p : CodedCondition P, p ≤ topP) :
    topP ∈ leftFilter F := by
  obtain ⟨p,hp⟩ := (leftFilter F).nonempty
  exact Order.PFilter.mem_of_le (htopP p) hp

/-- Exact left-coordinate valuation on all original raw name codes. -/
theorem codedNameEval_leftLiftName
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (sigma : ZFSet) :
    codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} (leftLiftName topQ sigma) =
      codedNameEval {p | p ∈ genericFilterSet P (leftFilter F)} sigma := by
  rw [leftLiftName,codedNameEval_relabelName_preimage]
  congr 1
  ext p
  change (ZFSet.pair p topQ.val ∈ genericFilterSet (ZFSet.prod P Q) F) ↔ _
  rw [pair_mem_genericFilterSet_product]
  have ht : topQ.val ∈ genericFilterSet Q (rightFilter F) :=
    (mem_genericFilterSet _ _ _).mpr ⟨topQ,right_top_mem F topQ htopQ,rfl⟩
  exact and_iff_left ht

/-- Exact right-coordinate valuation on all original raw name codes. -/
theorem codedNameEval_rightLiftName
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (topP : CodedCondition P) (htopP : ∀ p : CodedCondition P, p ≤ topP)
    (sigma : ZFSet) :
    codedNameEval {r | r ∈ genericFilterSet (ZFSet.prod P Q) F} (rightLiftName topP sigma) =
      codedNameEval {q | q ∈ genericFilterSet Q (rightFilter F)} sigma := by
  rw [rightLiftName,codedNameEval_relabelName_preimage]
  congr 1
  ext q
  change (ZFSet.pair topP.val q ∈ genericFilterSet (ZFSet.prod P Q) F) ↔ _
  rw [pair_mem_genericFilterSet_product]
  have ht : topP.val ∈ genericFilterSet P (leftFilter F) :=
    (mem_genericFilterSet _ _ _).mpr ⟨topP,left_top_mem F topP htopP,rfl⟩
  exact and_iff_right ht

omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] in
@[simp] theorem leftLiftName_codedCheck (topQ : CodedCondition Q) (topP x : ZFSet) :
    leftLiftName topQ (codedCheck topP x) = codedCheck (ZFSet.pair topP topQ.val) x :=
  relabelName_codedCheck _ _ _

omit [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] in
@[simp] theorem rightLiftName_codedCheck (topP : CodedCondition P) (topQ x : ZFSet) :
    rightLiftName topP (codedCheck topQ x) = codedCheck (ZFSet.pair topP.val topQ) x :=
  relabelName_codedCheck _ _ _

end SetForcing
end TuringJump.Models
