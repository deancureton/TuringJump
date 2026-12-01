module

public import TuringJump.Models.Products.ProductBoundedIntersection
public import TuringJump.Models.SetForcing.ProductOrderTable
public import TuringJump.Models.SetForcing.ProductGeneric
public import TuringJump.Models.ZF.ProductNameLiftClosure

/-! Bounded intersection of product-forcing extensions over a transitive
ZF ground, using coordinate genericity and internal name retention. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Actual product order retention from the component tables by one literal
bounded Separation, with the actual Cartesian square as bound. -/
theorem product_forcingOrderTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hP : P ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M) (hOQ : forcingOrderTable (P := Q) ∈ M) :
    forcingOrderTable (P := ZFSet.prod P Q) ∈ M := by
  have hR := ZFSetClosure.prod_mem hM hZF hP hQ
  have hRR := ZFSetClosure.prod_mem hM hZF hR hR
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (ZFSet.prod P Q) (ZFSet.prod P Q)⟩,hRR⟩,
      ⟨⟨P⟩,hP⟩,⟨⟨Q⟩,hQ⟩,⟨⟨forcingOrderTable (P := P)⟩,hOP⟩,
      ⟨⟨forcingOrderTable (P := Q)⟩,hOQ⟩,⟨⟨ZFSet.prod P Q⟩,hR⟩]
  let test : DeltaZero 7 :=
    .existsMem 5 (.existsMem 5 (.existsMem 1 (.existsMem 1 (.existsMem 2 (.existsMem 2
      (.and (DeltaZero.orderedPairTest 6 7 8)
        (.and (DeltaZero.orderedPairTest 7 9 11)
          (.and (DeltaZero.orderedPairTest 8 10 12)
            (.and (DeltaZero.pairMemTest 3 9 10) (DeltaZero.pairMemTest 4 11 12))))))))))
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF test v
  have he : ZFSet.sep (fun z => test.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (v 0).val.value =
      forcingOrderTable (P := ZFSet.prod P Q) := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hh : test.Satisfies (· ∈ ·)
        (fun i => (Fin.snoc (α := fun _ => SetUniverse) (fun i : Fin 6 => (v i).val) (⟨z⟩ : SetUniverse) i).value) ↔
        z ∈ forcingOrderTable (P := ZFSet.prod P Q) := by
      rw [← productOrderTest_iff_mem (P := P) (Q := Q) z,
        DeltaZero.satisfies_productOrderTest]
      simp only [test,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,
        DeltaZero.satisfies_orderedPairTest,DeltaZero.satisfies_pairMemTest]
      rfl
    rw [hh]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

/-- Ordinary product genericity descends to the left coordinate using the
actual retained dense pullback D × Q in the original ZF ground. -/
theorem leftFilter_model_generic_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hQ : Q ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) :
    ∀ D ∈ M, CodedDense P D → ∃ p ∈ leftFilter F, p.val ∈ D := by
  intro D hDM hD
  obtain ⟨r,hr,hrD⟩ := hg (ZFSet.prod D Q)
    (ZFSetClosure.prod_mem hM hZF hDM hQ) (codedDense_prod_left hD)
  obtain ⟨d,hd,q,hq,he⟩ := ZFSet.mem_prod.mp hrD
  obtain ⟨p,hp,q',hq',he'⟩ := ZFSet.mem_prod.mp r.mem
  obtain ⟨hpd,_⟩ := ZFSet.pair_inj.mp (he'.symm.trans he)
  refine ⟨⟨p,hp⟩,⟨⟨q',hq'⟩,?_⟩,hpd.symm ▸ hd⟩
  have er : productCondition (⟨p,hp⟩ : CodedCondition P) ⟨q',hq'⟩ = r :=
    CodedCondition.ext he'.symm
  exact er.symm ▸ hr

/-- The right coordinate is likewise ordinary M-generic over the same ground. -/
theorem rightFilter_model_generic_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hP : P ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) :
    ∀ D ∈ M, CodedDense Q D → ∃ q ∈ rightFilter F, q.val ∈ D := by
  intro D hDM hD
  obtain ⟨r,hr,hrD⟩ := hg (ZFSet.prod P D)
    (ZFSetClosure.prod_mem hM hZF hP hDM) (codedDense_prod_right hD)
  obtain ⟨p,hp,d,hd,he⟩ := ZFSet.mem_prod.mp hrD
  obtain ⟨p',hp',q,hq,he'⟩ := ZFSet.mem_prod.mp r.mem
  obtain ⟨_,hqd⟩ := ZFSet.pair_inj.mp (he'.symm.trans he)
  refine ⟨⟨q,hq⟩,⟨⟨p',hp'⟩,?_⟩,hqd.symm ▸ hd⟩
  have er : productCondition (⟨p',hp'⟩ : CodedCondition P) ⟨q,hq⟩ = r :=
    CodedCondition.ext he'.symm
  exact er.symm ▸ hr

/-- Actual product and coordinate atomic truth for an ordinary product generic
filter, with all native dense-set realization obligations discharged by ZF. -/
theorem product_coordinate_atomicTruth_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M) (hOQ : forcingOrderTable (P := Q) ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D) :
    AtomicTruth M F ∧ AtomicTruth M (leftFilter F) ∧ AtomicTruth M (rightFilter F) := by
  refine ⟨?_,?_,?_⟩
  · exact (forcing_truth_of_zf_model_generic hM hZF hω
      (ZFSetClosure.prod_mem hM hZF hP hQ)
      (product_forcingOrderTable_mem_zf hM hZF hP hQ hOP hOQ) F hg).1
  · exact (forcing_truth_of_zf_model_generic hM hZF hω hP hOP (leftFilter F)
      (leftFilter_model_generic_zf hM hZF hQ F hg)).1
  · exact (forcing_truth_of_zf_model_generic hM hZF hω hQ hOQ (rightFilter F)
      (rightFilter_model_generic_zf hM hZF hP F hg)).1

/-- Literal Separation retains the original forced part; its check-name witness
is constructed in the original ground, rather than postulated. -/
theorem forcedNamePart_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (top p : CodedCondition P) {sigma D : ZFSet} (hsigma : sigma ∈ M) (hD : D ∈ M) :
    forcedNamePart top p sigma D ∈ M := by
  let params : Fin 6 → membershipSetStructure M :=
    ![⟨⟨D⟩,hD⟩,⟨⟨top.val⟩,hM _ hP top.mem⟩,⟨⟨P⟩,hP⟩,
      ⟨⟨forcingOrderTable (P := P)⟩,hO⟩,⟨⟨p.val⟩,hM _ hP p.mem⟩,⟨⟨sigma⟩,hsigma⟩]
  let phi : membershipLanguage.Formula ((Fin 6 ⊕ Unit) ⊕ Unit) :=
    CheckNameRecursion.checkValueFormula.relabel
      ![Sum.inl (Sum.inl 1),Sum.inl (Sum.inr ()),Sum.inr ()] ⊓
    ZFForcingTranslation.atomicMemFormula.relabel
      ![Sum.inl (Sum.inl 2),Sum.inl (Sum.inl 3),Sum.inl (Sum.inl 4),
        Sum.inr (),Sum.inl (Sum.inl 5)]
  apply ZFSetClosure.sep_mem hM hZF (phi.iExs Unit) params
    (fun x => ForcesMem p (codedCheck top.val x) sigma)
  intro x
  simp only [Formula.realize_iExs,phi,Formula.realize_inf,Formula.realize_relabel]
  have hc (w : Unit → membershipSetStructure M) :
      Sum.elim (Sum.elim params (fun _ : Unit => x)) w ∘
        ![Sum.inl (Sum.inl 1),Sum.inl (Sum.inr ()),Sum.inr ()] =
        ![params 1,x,w ()] := by funext i; fin_cases i <;> rfl
  have hf (w : Unit → membershipSetStructure M) :
      Sum.elim (Sum.elim params (fun _ : Unit => x)) w ∘
        ![Sum.inl (Sum.inl 2),Sum.inl (Sum.inl 3),Sum.inl (Sum.inl 4),
          Sum.inr (),Sum.inl (Sum.inl 5)] =
        ![params 2,params 3,params 4,w (),params 5] := by
    funext i; fin_cases i <;> rfl
  simp only [hc,hf,CheckNameRecursion.checkValueFormula_model_iff hM hZF hω]
  have ha (y : membershipSetStructure M) :
      ZFForcingTranslation.atomicMemFormula.Realize
        ![params 2,params 3,params 4,y,params 5] ↔ ForcesMem p y.val.value sigma := by
    exact ZFForcingTranslation.atomicMemFormula_model hM hZF hω
      ⟨⟨P⟩,hP⟩ ⟨⟨forcingOrderTable (P := P)⟩,hO⟩
      ⟨⟨p.val⟩,hM _ hP p.mem⟩ y ⟨⟨sigma⟩,hsigma⟩
      (fun q r => pair_mem_forcingOrderTable q r) p.mem
  simp only [ha]
  constructor
  · rintro ⟨w,hw,hm⟩
    exact hw ▸ hm
  · intro hm
    let y : membershipSetStructure M := ⟨⟨codedCheck top.val x.val.value⟩,
      CheckNameRecursion.codedCheck_mem_zf hM hZF hω (hM _ hP top.mem) x.property⟩
    exact ⟨fun _ => y,rfl,hm⟩

/-- Every ground-bounded set in both actual coordinate extensions belongs to
that same original countable transitive ZF ground. All name and forcing closure
premises are constructed from ZF, with ordinary product genericity. -/
theorem bounded_codedExtension_intersection_mem_zf
    (M : ZFSet) (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M) (hOQ : forcingOrderTable (P := Q) ∈ M)
    (topP : CodedCondition P) (htopP : ∀ p : CodedCondition P, p ≤ topP)
    (topQ : CodedCondition Q) (htopQ : ∀ q : CodedCondition Q, q ≤ topQ)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P Q)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod P Q) D → ∃ r ∈ F, r.val ∈ D)
    (X D : ZFSet) (hD : D ∈ M) (hXD : X ⊆ D)
    (hXL : X ∈ codedExtension M {p | p ∈ genericFilterSet P (leftFilter F)})
    (hXR : X ∈ codedExtension M {q | q ∈ genericFilterSet Q (rightFilter F)}) :
    X ∈ M := by
  obtain ⟨hproductTruth,hleftTruth,_⟩ :=
    product_coordinate_atomicTruth_zf hM hZF hω hP hQ hOP hOQ F hg
  exact bounded_codedExtension_intersection_mem M hMc hM
    (ZFSetClosure.prod_mem hM hZF hP hQ)
    (product_forcingOrderTable_mem_zf hM hZF hP hQ hOP hOQ)
    topP htopP topQ htopQ F hproductTruth hleftTruth
    (fun _ hsigma => leftLiftName_mem_zf hM hZF hω topQ (hM _ hQ topQ.mem) hsigma)
    (fun _ htau => rightLiftName_mem_zf hM hZF hω topP (hM _ hP topP.mem) htau)
    (fun _ hx => CheckNameRecursion.codedCheck_mem_zf hM hZF hω
      (hM _ hP topP.mem) hx)
    (fun p _ _ hsigma hD => forcedNamePart_mem_zf hM hZF hω hP hOP topP p hsigma hD)
    X D hD hXD hXL hXR

end TuringJump.Models.SetForcing
