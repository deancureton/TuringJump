module

public import TuringJump.Models.DenseSuborders.ProductTransport
public import TuringJump.Models.IndexedCohen.AdaptiveReal

/-! Interchanging two raw columns preserves the entire extension and every
untouched forcing coordinate. No program condition is asserted preserved. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.TwoColumnSwapTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder

variable {P R : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition R)]

noncomputable def swapCondition : CodedCondition (ZFSet.prod P P) ≃o CodedCondition (ZFSet.prod P P) where
  toFun p := productCondition (productConditionEquiv P P p).2 (productConditionEquiv P P p).1
  invFun p := productCondition (productConditionEquiv P P p).2 (productConditionEquiv P P p).1
  left_inv p := by simp only [productConditionEquiv_productCondition]; exact productCondition_equiv p
  right_inv p := by simp only [productConditionEquiv_productCondition]; exact productCondition_equiv p
  map_rel_iff' := by
    intro p q
    change productCondition (productConditionEquiv P P p).2 (productConditionEquiv P P p).1 ≤
      productCondition (productConditionEquiv P P q).2 (productConditionEquiv P P q).1 ↔ p ≤ q
    rw [productCondition_le_iff]
    exact and_comm.trans (product_le_iff p q).symm

@[simp] theorem swapCondition_productCondition (p q : CodedCondition P) :
    swapCondition (productCondition p q) = productCondition q p := by
  simp [swapCondition]

private def swapTest : DeltaZero 4 :=
  .existsMem 1 (.existsMem 1 (.existsMem 2 (.existsMem 2
    (.and (.orderedPairTest 3 6 7)
      (.and (.orderedPairTest 6 4 5) (.orderedPairTest 7 5 4))))))

private theorem swapTest_iff (z : ZFSet) :
    swapTest.Satisfies (· ∈ ·) ![ZFSet.prod (ZFSet.prod P P) (ZFSet.prod P P),P,ZFSet.prod P P,z] ↔
      z ∈ projectionTable (swapCondition (P := P)).toOrderEmbedding := by
  simp only [swapTest,DeltaZero.satisfies_existsMem,DeltaZero.Satisfies,DeltaZero.satisfies_orderedPairTest]
  change (∃ a ∈ P, ∃ b ∈ P, ∃ x ∈ ZFSet.prod P P, ∃ y ∈ ZFSet.prod P P,
    z = ZFSet.pair x y ∧ x = ZFSet.pair a b ∧ y = ZFSet.pair b a) ↔ _
  constructor
  · rintro ⟨a,ha,b,hb,x,hx,y,hy,rfl,rfl,rfl⟩
    exact (pair_mem_projectionTable _ (productCondition ⟨a,ha⟩ ⟨b,hb⟩)
      (productCondition ⟨b,hb⟩ ⟨a,ha⟩)).mpr (swapCondition_productCondition _ _)
  · intro hz
    obtain ⟨_,x,hx⟩ := ZFSet.mem_sep.mp hz
    let a := (productConditionEquiv P P x).1
    let b := (productConditionEquiv P P x).2
    have he : x.val = ZFSet.pair a.val b.val :=
      (congrArg CodedCondition.val (productCondition_equiv x)).symm
    exact ⟨a.val,a.mem,b.val,b.mem,x.val,x.mem,(swapCondition x).val,(swapCondition x).mem,hx,he,rfl⟩

/-- The actual literal swap graph is constructed by bounded Separation. -/
theorem swap_projectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hP : P ∈ M) :
    projectionTable (swapCondition (P := P)).toOrderEmbedding ∈ M := by
  have hPP := ZFSetClosure.prod_mem hM hZF hP hP
  have hB := ZFSetClosure.prod_mem hM hZF hPP hPP
  let v : Fin 3 → membershipSetStructure M := ![⟨⟨ZFSet.prod (ZFSet.prod P P) (ZFSet.prod P P)⟩,hB⟩,
    ⟨⟨P⟩,hP⟩,⟨⟨ZFSet.prod P P⟩,hPP⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF swapTest v
  have he : ZFSet.sep (fun z => swapTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun k => (v k).val) ⟨z⟩))
      (ZFSet.prod (ZFSet.prod P P) (ZFSet.prod P P)) =
      projectionTable (swapCondition (P := P)).toOrderEmbedding := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun k => (Fin.snoc (α := fun _ => SetUniverse)
        (fun k => (v k).val) (⟨z⟩ : SetUniverse) k).value) =
        ![ZFSet.prod (ZFSet.prod P P) (ZFSet.prod P P),P,ZFSet.prod P P,z] := by
      funext k; fin_cases k <;> rfl
    rw [hv,swapTest_iff]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

private def identityTest : DeltaZero 3 := .existsMem 1 (.orderedPairTest 2 3 3)

/-- The entire identity graph is also retained, rather than just its entries. -/
theorem identity_projectionTable_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hP : P ∈ M) :
    projectionTable ((OrderIso.refl (CodedCondition P)).toOrderEmbedding) ∈ M := by
  have hB := ZFSetClosure.prod_mem hM hZF hP hP
  let v : Fin 2 → membershipSetStructure M := ![⟨⟨ZFSet.prod P P⟩,hB⟩,⟨⟨P⟩,hP⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF identityTest v
  have he : ZFSet.sep (fun z => identityTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun k => (v k).val) ⟨z⟩)) (ZFSet.prod P P) =
      projectionTable ((OrderIso.refl (CodedCondition P)).toOrderEmbedding) := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse]
    have hv : (fun k => (Fin.snoc (α := fun _ => SetUniverse)
        (fun k => (v k).val) (⟨z⟩ : SetUniverse) k).value) = ![ZFSet.prod P P,P,z] := by
      funext k; fin_cases k <;> rfl
    rw [hv]
    simp only [identityTest,DeltaZero.satisfies_existsMem,DeltaZero.satisfies_orderedPairTest]
    change (z ∈ ZFSet.prod P P ∧ ∃ a ∈ P, z = ZFSet.pair a a) ↔ _
    constructor
    · rintro ⟨_,a,ha,rfl⟩
      exact (pair_mem_projectionTable _ ⟨a,ha⟩ ⟨a,ha⟩).mpr rfl
    · intro hz
      obtain ⟨hz,p,rfl⟩ := ZFSet.mem_sep.mp hz
      exact ⟨hz,p.val,p.mem,rfl⟩
  exact he ▸ hs

/-- An actual ordinary generic for swap×id, with full extension equality and
all untouched conditions unchanged. -/
theorem exists_swap_model_generic_same_extension_zf {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hP : P ∈ M) (hR : R ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P P) R)))
    (hg : ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P P) R) D → ∃ p ∈ F, p.val ∈ D) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P P) R)),
      (∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P P) R) D → ∃ p ∈ G, p.val ∈ D) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ G} ∧
      rightFilter G = rightFilter F ∧
      (∀ d, productEmbedding (swapCondition (P := P)).toOrderEmbedding d ∈ G ↔ d ∈ F) := by
  have hPP := ZFSetClosure.prod_mem hM hZF hP hP
  have hOPP := IndexedCohen.Coding.productForcingOrderTable_mem_zf hM hZF hP hP hOP hOP
  obtain ⟨G,hgG,hN,hRfilter,htrace⟩ := exists_product_model_generic_same_codedExtension_zf
    ((OrderIso.refl (CodedCondition (ZFSet.prod P P))).toOrderEmbedding) (swapCondition (P := P)).toOrderEmbedding
    hM hZF hw hPP hPP hPP hR (identity_projectionTable_mem_zf hM hZF hPP)
    (swap_projectionTable_mem_zf hM hZF hP) hOPP hOPP hOR
    (fun p => ⟨p,le_rfl⟩) (fun p => ⟨swapCondition.symm p,le_of_eq (swapCondition.apply_symm_apply p)⟩) F hg
  refine ⟨G,hgG,hN,hRfilter,?_⟩
  intro d
  have hid : productEmbedding (R := R)
      (OrderIso.refl (CodedCondition (ZFSet.prod P P))).toOrderEmbedding d = d :=
    productCondition_equiv d
  simpa only [hid] using htrace d

/-- The two actual projected filters exchange places. -/
theorem left_left_eq_right_left_of_swap_trace
    (F G : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P P) R)))
    (h : ∀ d, productEmbedding (swapCondition (P := P)).toOrderEmbedding d ∈ G ↔ d ∈ F) :
    leftFilter (leftFilter G) = rightFilter (leftFilter F) := by
  ext p
  constructor
  · rintro ⟨q,r,hr⟩
    refine ⟨q,r,?_⟩
    have he := h (productCondition (productCondition q p) r)
    rw [productEmbedding_productCondition] at he
    change productCondition (swapCondition (productCondition q p)) r ∈ G ↔ _ at he
    rw [swapCondition_productCondition] at he
    exact he.mp hr
  · rintro ⟨q,r,hr⟩
    refine ⟨q,r,?_⟩
    have he := h (productCondition (productCondition q p) r)
    rw [productEmbedding_productCondition] at he
    change productCondition (swapCondition (productCondition q p)) r ∈ G ↔ _ at he
    rw [swapCondition_productCondition] at he
    exact he.mpr hr

theorem right_left_eq_left_left_of_swap_trace
    (F G : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P P) R)))
    (h : ∀ d, productEmbedding (swapCondition (P := P)).toOrderEmbedding d ∈ G ↔ d ∈ F) :
    rightFilter (leftFilter G) = leftFilter (leftFilter F) := by
  ext p
  constructor
  · rintro ⟨q,r,hr⟩
    refine ⟨q,r,?_⟩
    have he := h (productCondition (productCondition p q) r)
    rw [productEmbedding_productCondition] at he
    change productCondition (swapCondition (productCondition p q)) r ∈ G ↔ _ at he
    rw [swapCondition_productCondition] at he
    exact he.mp hr
  · rintro ⟨q,r,hr⟩
    refine ⟨q,r,?_⟩
    have he := h (productCondition (productCondition p q) r)
    rw [productEmbedding_productCondition] at he
    change productCondition (swapCondition (productCondition p q)) r ∈ G ↔ _ at he
    rw [swapCondition_productCondition] at he
    exact he.mpr hr

/-- Intended raw application: every table and both swapped reals are derived
in the original ZF ground. The aux filter and full extension remain identical. -/
theorem exists_raw_swap_model_generic_same_extension_zf
    {M R : ZFSet} [Preorder (CodedCondition R)] (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M) :
    letI := WordPairCohenGroundEmbedding.natCohenPreorder
    ∀ F : Order.PFilter (CodedCondition (ZFSet.prod
        (ZFSet.prod WordPairCohenGroundEmbedding.natCohenConditionSet WordPairCohenGroundEmbedding.natCohenConditionSet) R)),
      (∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod WordPairCohenGroundEmbedding.natCohenConditionSet WordPairCohenGroundEmbedding.natCohenConditionSet) R) D → ∃ p ∈ F, p.val ∈ D) →
      ∃ G : Order.PFilter (CodedCondition (ZFSet.prod
        (ZFSet.prod WordPairCohenGroundEmbedding.natCohenConditionSet WordPairCohenGroundEmbedding.natCohenConditionSet) R)),
        (∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod WordPairCohenGroundEmbedding.natCohenConditionSet WordPairCohenGroundEmbedding.natCohenConditionSet) R) D → ∃ p ∈ G, p.val ∈ D) ∧
        codedExtension M {p | p ∈ genericFilterSet _ F} = codedExtension M {p | p ∈ genericFilterSet _ G} ∧
        rightFilter G = rightFilter F ∧
        (∀ d, productEmbedding (swapCondition (P := WordPairCohenGroundEmbedding.natCohenConditionSet)).toOrderEmbedding d ∈ G ↔ d ∈ F) ∧
        IndexedCohenAdaptiveReal.rawNatReal (leftFilter (leftFilter G)) =
          IndexedCohenAdaptiveReal.rawNatReal (rightFilter (leftFilter F)) ∧
        IndexedCohenAdaptiveReal.rawNatReal (rightFilter (leftFilter G)) =
          IndexedCohenAdaptiveReal.rawNatReal (leftFilter (leftFilter F)) := by
  let := WordPairCohenGroundEmbedding.natCohenPreorder
  intro F hg
  obtain ⟨G,hgG,hN,hRest,hTrace⟩ := exists_swap_model_generic_same_extension_zf hM hZF hw
    (WordPairCohenGroundEmbedding.natCohenConditionSet_mem_zf hM hZF hw) hR
    (WordPairCohenGroundEmbedding.natCohenOrderTable_mem_zf hM hZF hw) hOR F hg
  refine ⟨G,hgG,hN,hRest,hTrace,?_,?_⟩
  · rw [left_left_eq_right_left_of_swap_trace F G hTrace]
  · rw [right_left_eq_left_left_of_swap_trace F G hTrace]

end TuringJump.Models.TwoColumnSwapTransport
