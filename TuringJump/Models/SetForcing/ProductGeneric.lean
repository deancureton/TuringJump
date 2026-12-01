module

public import TuringJump.Models.SetForcing.Product
public import TuringJump.Models.Membership.Products

/-! Ordinary genericity of the actual coordinate filters, by actual dense lifts. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

theorem codedDense_prod_left {D : ZFSet} (hD : CodedDense P D) :
    CodedDense (ZFSet.prod P Q) (ZFSet.prod D Q) := by
  intro r
  obtain ⟨p,hp,hpD⟩ := hD (productConditionEquiv P Q r).1
  refine ⟨productCondition p (productConditionEquiv P Q r).2, ?_, ?_⟩
  · rw [product_le_iff, productConditionEquiv_productCondition]
    exact ⟨hp,le_rfl⟩
  · exact ZFSet.mem_prod.mpr ⟨p.val,hpD,_,(productConditionEquiv P Q r).2.mem,rfl⟩

theorem codedDense_prod_right {D : ZFSet} (hD : CodedDense Q D) :
    CodedDense (ZFSet.prod P Q) (ZFSet.prod P D) := by
  intro r
  obtain ⟨q,hq,hqD⟩ := hD (productConditionEquiv P Q r).2
  refine ⟨productCondition (productConditionEquiv P Q r).1 q, ?_, ?_⟩
  · rw [product_le_iff, productConditionEquiv_productCondition]
    exact ⟨le_rfl,hq⟩
  · exact ZFSet.mem_prod.mpr ⟨_,(productConditionEquiv P Q r).1.mem,q.val,hqD,rfl⟩

/-- Every original model-coded dense set is met by the constructed left filter. -/
theorem leftFilter_model_generic {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hQ : Q ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D →
      ∃ r : CodedCondition (ZFSet.prod P Q), r ∈ F ∧ r.val ∈ D) :
    ∀ D ∈ M, CodedDense P D → ∃ p : CodedCondition P, p ∈ leftFilter F ∧ p.val ∈ D := by
  intro D hDM hD
  obtain ⟨r,hr,hrD⟩ := hg (ZFSet.prod D Q)
    (transitiveModel_prod_mem hM ht hDM hQ) (codedDense_prod_left hD)
  obtain ⟨d,hd,q,hq,he⟩ := ZFSet.mem_prod.mp hrD
  obtain ⟨p,hp,q',hq',he'⟩ := ZFSet.mem_prod.mp r.mem
  obtain ⟨hpd,hqq⟩ := ZFSet.pair_inj.mp (he'.symm.trans he)
  refine ⟨⟨p,hp⟩,⟨⟨q',hq'⟩,?_⟩,hpd.symm ▸ hd⟩
  have er : productCondition (⟨p,hp⟩ : CodedCondition P) ⟨q',hq'⟩ = r :=
    CodedCondition.ext he'.symm
  exact er.symm ▸ hr

/-- Every original model-coded dense set is met by the constructed right filter. -/
theorem rightFilter_model_generic {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) (hP : P ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D →
      ∃ r : CodedCondition (ZFSet.prod P Q), r ∈ F ∧ r.val ∈ D) :
    ∀ D ∈ M, CodedDense Q D → ∃ q : CodedCondition Q, q ∈ rightFilter F ∧ q.val ∈ D := by
  intro D hDM hD
  obtain ⟨r,hr,hrD⟩ := hg (ZFSet.prod P D)
    (transitiveModel_prod_mem hM ht hP hDM) (codedDense_prod_right hD)
  obtain ⟨p,hp,d,hd,he⟩ := ZFSet.mem_prod.mp hrD
  obtain ⟨p',hp',q,hq,he'⟩ := ZFSet.mem_prod.mp r.mem
  obtain ⟨hpp,hqd⟩ := ZFSet.pair_inj.mp (he'.symm.trans he)
  refine ⟨⟨q,hq⟩,⟨⟨p',hp'⟩,?_⟩,hqd.symm ▸ hd⟩
  have er : productCondition (⟨p',hp'⟩ : CodedCondition P) ⟨q,hq⟩ = r :=
    CodedCondition.ext he'.symm
  exact er.symm ▸ hr

end TuringJump.Models.SetForcing
