module

public import TuringJump.Models.SetForcing.CountableGeneric

/-! Actual set-coded products and coordinate filters of arbitrary original
preorders. No genericity, iteration or intersection theorem is assumed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P Q : ZFSet}

def productCondition (p : CodedCondition P) (q : CodedCondition Q) :
    CodedCondition (ZFSet.prod P Q) :=
  ⟨ZFSet.pair p.val q.val, ZFSet.mem_prod.mpr ⟨p.val,p.mem,q.val,q.mem,rfl⟩⟩

@[simp] theorem productCondition_val (p : CodedCondition P) (q : CodedCondition Q) :
    (productCondition p q).val = ZFSet.pair p.val q.val := rfl

noncomputable def productConditionEquiv (P Q : ZFSet) :
    CodedCondition (ZFSet.prod P Q) ≃ (CodedCondition P × CodedCondition Q) :=
  (Equiv.ofBijective (fun pq : CodedCondition P × CodedCondition Q =>
    productCondition pq.1 pq.2) ⟨by
      intro x y h
      obtain ⟨h1,h2⟩ := ZFSet.pair_inj.mp (congrArg CodedCondition.val h)
      exact Prod.ext (CodedCondition.ext h1) (CodedCondition.ext h2), by
      intro r
      obtain ⟨p,hp,q,hq,he⟩ := ZFSet.mem_prod.mp r.mem
      exact ⟨(⟨p,hp⟩,⟨q,hq⟩),CodedCondition.ext he.symm⟩⟩).symm

@[simp] theorem productConditionEquiv_productCondition
    (p : CodedCondition P) (q : CodedCondition Q) :
    productConditionEquiv P Q (productCondition p q) = (p,q) :=
  (productConditionEquiv P Q).apply_symm_apply (p,q)

@[simp] theorem productCondition_equiv (r : CodedCondition (ZFSet.prod P Q)) :
    productCondition (productConditionEquiv P Q r).1
      (productConditionEquiv P Q r).2 = r :=
  (productConditionEquiv P Q).symm_apply_apply r

variable [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

noncomputable instance productPreorder : Preorder (CodedCondition (ZFSet.prod P Q)) :=
  Preorder.lift (productConditionEquiv P Q)

theorem product_le_iff (r s : CodedCondition (ZFSet.prod P Q)) :
    r ≤ s ↔ (productConditionEquiv P Q r).1 ≤ (productConditionEquiv P Q s).1 ∧
      (productConditionEquiv P Q r).2 ≤ (productConditionEquiv P Q s).2 := Iff.rfl

@[simp] theorem productCondition_le_iff (p p' : CodedCondition P)
    (q q' : CodedCondition Q) :
    productCondition p q ≤ productCondition p' q' ↔ p ≤ p' ∧ q ≤ q' := by
  rw [product_le_iff,productConditionEquiv_productCondition,productConditionEquiv_productCondition]

noncomputable def leftFilter (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) :
    Order.PFilter (CodedCondition P) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {p | ∃ q : CodedCondition Q, productCondition p q ∈ F})
    (by obtain ⟨r,hr⟩ := F.nonempty
        exact ⟨(productConditionEquiv P Q r).1,(productConditionEquiv P Q r).2,by simpa using hr⟩)
    (by intro p hp p' hp'
        obtain ⟨q,hq⟩ := hp
        obtain ⟨q',hq'⟩ := hp'
        obtain ⟨r,hr,hrp,hrp'⟩ := F.directed _ hq _ hq'
        refine ⟨(productConditionEquiv P Q r).1,?_,?_,?_⟩
        · exact ⟨(productConditionEquiv P Q r).2,by simpa using hr⟩
        · simpa using ((product_le_iff _ _).mp hrp).1
        · simpa using ((product_le_iff _ _).mp hrp').1)
    (by intro p p' hpp' hp
        obtain ⟨q,hq⟩ := hp
        exact ⟨q,Order.PFilter.mem_of_le ((productCondition_le_iff _ _ _ _).mpr ⟨hpp',le_rfl⟩) hq⟩))

noncomputable def rightFilter (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) :
    Order.PFilter (CodedCondition Q) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {q | ∃ p : CodedCondition P, productCondition p q ∈ F})
    (by obtain ⟨r,hr⟩ := F.nonempty
        exact ⟨(productConditionEquiv P Q r).2,(productConditionEquiv P Q r).1,by simpa using hr⟩)
    (by intro q hq q' hq'
        obtain ⟨p,hp⟩ := hq
        obtain ⟨p',hp'⟩ := hq'
        obtain ⟨r,hr,hrq,hrq'⟩ := F.directed _ hp _ hp'
        refine ⟨(productConditionEquiv P Q r).2,?_,?_,?_⟩
        · exact ⟨(productConditionEquiv P Q r).1,by simpa using hr⟩
        · simpa using ((product_le_iff _ _).mp hrq).2
        · simpa using ((product_le_iff _ _).mp hrq').2)
    (by intro q q' hqq' hq
        obtain ⟨p,hp⟩ := hq
        exact ⟨p,Order.PFilter.mem_of_le ((productCondition_le_iff _ _ _ _).mpr ⟨le_rfl,hqq'⟩) hp⟩))

@[simp] theorem mem_leftFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) (p : CodedCondition P) :
    p ∈ leftFilter F ↔ ∃ q : CodedCondition Q, productCondition p q ∈ F := Iff.rfl

@[simp] theorem mem_rightFilter
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q))) (q : CodedCondition Q) :
    q ∈ rightFilter F ↔ ∃ p : CodedCondition P, productCondition p q ∈ F := Iff.rfl

theorem productCondition_mem_iff
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (p : CodedCondition P) (q : CodedCondition Q) :
    productCondition p q ∈ F ↔ p ∈ leftFilter F ∧ q ∈ rightFilter F := by
  constructor
  · intro h
    exact ⟨⟨q,h⟩,⟨p,h⟩⟩
  · rintro ⟨⟨q',hq'⟩,⟨p',hp'⟩⟩
    obtain ⟨r,hr,hrp,hrq⟩ := F.directed _ hq' _ hp'
    apply Order.PFilter.mem_of_le (y := productCondition p q) ?_ hr
    exact (product_le_iff _ _).mpr ⟨by simpa using ((product_le_iff _ _).mp hrp).1,
      by simpa using ((product_le_iff _ _).mp hrq).2⟩

end TuringJump.Models.SetForcing
