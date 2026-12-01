module

public import TuringJump.Models.IndexedCohen.ColumnFactorization

/-! Dense re-presentation with an untouched forcing factor. -/

@[expose] public section
namespace TuringJump.Models.SetForcing.DenseSuborder

variable {D P Q R : ZFSet.{0}} [Preorder (CodedCondition D)]
  [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
  [Preorder (CodedCondition R)]

/-- The literal product embedding retains the entire right condition. -/
noncomputable def productEmbedding (i : CodedCondition D ↪o CodedCondition P) :
    CodedCondition (ZFSet.prod D R) ↪o CodedCondition (ZFSet.prod P R) where
  toFun x := productCondition (i (productConditionEquiv D R x).1)
    (productConditionEquiv D R x).2
  inj' := by
    intro x y h
    have hh := congrArg (productConditionEquiv P R) h
    simp only [productConditionEquiv_productCondition, Prod.mk.injEq] at hh
    exact (productConditionEquiv D R).injective (Prod.ext (i.injective hh.1) hh.2)
  map_rel_iff' := by
    intro x y
    change productCondition _ _ ≤ productCondition _ _ ↔ _
    rw [productCondition_le_iff, i.le_iff_le]
    rfl

@[simp] theorem productEmbedding_productCondition
    (i : CodedCondition D ↪o CodedCondition P) (d : CodedCondition D)
    (r : CodedCondition R) :
    productEmbedding i (productCondition d r) = productCondition (i d) r := by
  simp [productEmbedding]

theorem productEmbedding_dense (i : CodedCondition D ↪o CodedCondition P)
    (hi : ∀ p, ∃ d, i d ≤ p) :
    ∀ p : CodedCondition (ZFSet.prod P R), ∃ d, productEmbedding i d ≤ p := by
  intro p
  obtain ⟨d,hd⟩ := hi (productConditionEquiv P R p).1
  refine ⟨productCondition d (productConditionEquiv P R p).2, ?_⟩
  rw [productEmbedding_productCondition, product_le_iff]
  simpa using And.intro hd (le_refl (productConditionEquiv P R p).2)

/-- Exact right-filter equality follows from actual common trace and cofinality. -/
theorem rightFilter_eq_of_product_trace
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P R)))
    (G : Order.PFilter (CodedCondition (ZFSet.prod Q R)))
    (hF : SourceCofinal (productEmbedding i) F)
    (hG : SourceCofinal (productEmbedding j) G)
    (htrace : ∀ d, productEmbedding j d ∈ G ↔ productEmbedding i d ∈ F) :
    rightFilter G = rightFilter F := by
  ext r
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨d,hd,hle⟩ := hG _ hq
    have hdF := (htrace d).mp hd
    let a := (productConditionEquiv D R d).1
    let s := (productConditionEquiv D R d).2
    have hs : s ≤ r := by
      simpa [productEmbedding, s] using ((product_le_iff _ _).mp hle).2
    exact ⟨i a, Order.PFilter.mem_of_le
      ((productCondition_le_iff _ _ _ _).mpr ⟨le_rfl,hs⟩) hdF⟩
  · rintro ⟨p,hp⟩
    obtain ⟨d,hd,hle⟩ := hF _ hp
    have hdG := (htrace d).mpr hd
    let a := (productConditionEquiv D R d).1
    let s := (productConditionEquiv D R d).2
    have hs : s ≤ r := by
      simpa [productEmbedding, s] using ((product_le_iff _ _).mp hle).2
    exact ⟨j a, Order.PFilter.mem_of_le
      ((productCondition_le_iff _ _ _ _).mpr ⟨le_rfl,hs⟩) hdG⟩

/-- Parameters: bound, D, P, R, graph(i), D×R, P×R; candidate last.
All decomposition witnesses have literal membership bounds. -/
def productProjectionTest : DeltaZero 8 :=
  .existsMem 5 (.existsMem 6 (.existsMem 1 (.existsMem 2 (.existsMem 3
    (.and (.orderedPairTest 7 8 9)
      (.and (.orderedPairTest 8 10 12)
        (.and (.orderedPairTest 9 11 12) (.pairMemTest 4 10 11))))))))

private theorem productProjectionTest_iff
    (i : CodedCondition D ↪o CodedCondition P) (z : ZFSet) :
    productProjectionTest.Satisfies (· ∈ ·)
      ![ZFSet.prod (ZFSet.prod D R) (ZFSet.prod P R),D,P,R,projectionTable i,
        ZFSet.prod D R,ZFSet.prod P R,z] ↔
      z ∈ projectionTable (productEmbedding (R := R) i) := by
  simp only [productProjectionTest, DeltaZero.satisfies_existsMem,
    DeltaZero.Satisfies, DeltaZero.satisfies_orderedPairTest,
    DeltaZero.satisfies_pairMemTest]
  change (∃ a ∈ ZFSet.prod D R, ∃ b ∈ ZFSet.prod P R,
    ∃ d ∈ D, ∃ p ∈ P, ∃ r ∈ R,
      z = ZFSet.pair a b ∧ a = ZFSet.pair d r ∧
        b = ZFSet.pair p r ∧ ZFSet.pair d p ∈ projectionTable i) ↔ _
  constructor
  · rintro ⟨a,ha,b,hb,d,hd,p,hp,r,hr,hz,he,hf,hg⟩
    have hi : i ⟨d,hd⟩ = ⟨p,hp⟩ := (pair_mem_projectionTable i _ _).mp hg
    rw [hz,he,hf]
    exact (pair_mem_projectionTable (productEmbedding i)
      (productCondition ⟨d,hd⟩ ⟨r,hr⟩) (productCondition ⟨p,hp⟩ ⟨r,hr⟩)).mpr
        (by rw [productEmbedding_productCondition,hi])
  · intro hz
    obtain ⟨_,x,hx⟩ := ZFSet.mem_sep.mp hz
    let d := (productConditionEquiv D R x).1
    let r := (productConditionEquiv D R x).2
    have he : x.val = ZFSet.pair d.val r.val :=
      (congrArg CodedCondition.val (productCondition_equiv x)).symm
    exact ⟨x.val,x.mem,(productEmbedding i x).val,(productEmbedding i x).mem,
      d.val,d.mem,(i d).val,(i d).mem,r.val,r.mem,hx,he,rfl,
      (pair_mem_projectionTable i d (i d)).mpr rfl⟩

/-- Construct the actual lifted graph in the original ZF ground by finite
literal Separation from the original graph and the untouched domain. -/
theorem productEmbedding_projectionTable_mem_zf
    (i : CodedCondition D ↪o CodedCondition P) {M : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hD : D ∈ M) (hP : P ∈ M) (hR : R ∈ M)
    (hI : projectionTable i ∈ M) :
    projectionTable (productEmbedding (R := R) i) ∈ M := by
  have hDR := ZFSetClosure.prod_mem hM hZF hD hR
  have hPR := ZFSetClosure.prod_mem hM hZF hP hR
  have hB := ZFSetClosure.prod_mem hM hZF hDR hPR
  let v : Fin 7 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (ZFSet.prod D R) (ZFSet.prod P R)⟩,hB⟩,
      ⟨⟨D⟩,hD⟩,⟨⟨P⟩,hP⟩,⟨⟨R⟩,hR⟩,⟨⟨projectionTable i⟩,hI⟩,
      ⟨⟨ZFSet.prod D R⟩,hDR⟩,⟨⟨ZFSet.prod P R⟩,hPR⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF productProjectionTest v
  have he : ZFSet.sep (fun z => productProjectionTest.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun k => (v k).val) ⟨z⟩))
      (ZFSet.prod (ZFSet.prod D R) (ZFSet.prod P R)) =
      projectionTable (productEmbedding (R := R) i) := by
    ext z
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse]
    have hv : (fun k => (Fin.snoc (α := fun _ => SetUniverse)
        (fun k => (v k).val) (⟨z⟩ : SetUniverse) k).value) =
        ![ZFSet.prod (ZFSet.prod D R) (ZFSet.prod P R),D,P,R,projectionTable i,
          ZFSet.prod D R,ZFSet.prod P R,z] := by
      funext k; fin_cases k <;> rfl
    rw [hv,productProjectionTest_iff i z]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

/-- Re-present the left factor while retaining the entire forcing context:
ordinary genericity in the same ground, equality of the full extensions, and
literal equality of the untouched coordinate filters. Only component domains,
order tables, and the two original embedding graphs are retained hypotheses. -/
theorem exists_product_model_generic_same_codedExtension_zf
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hD : D ∈ M) (hP : P ∈ M)
    (hQ : Q ∈ M) (hR : R ∈ M)
    (hI : projectionTable i ∈ M) (hJ : projectionTable j ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M)
    (hOQ : forcingOrderTable (P := Q) ∈ M)
    (hOR : forcingOrderTable (P := R) ∈ M)
    (hi : ∀ p, ∃ d, i d ≤ p) (hj : ∀ q, ∃ d, j d ≤ q)
    (F : Order.PFilter (CodedCondition (ZFSet.prod P R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod P R) E →
      ∃ p : CodedCondition (ZFSet.prod P R), p ∈ F ∧ p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod Q R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod Q R) E →
        ∃ q : CodedCondition (ZFSet.prod Q R), q ∈ G ∧ q.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet (ZFSet.prod P R) F} =
        codedExtension M {q | q ∈ genericFilterSet (ZFSet.prod Q R) G} ∧
      rightFilter G = rightFilter F ∧
      (∀ d, productEmbedding j d ∈ G ↔ productEmbedding i d ∈ F) := by
  have hDR := ZFSetClosure.prod_mem hM hZF hD hR
  have hPR := ZFSetClosure.prod_mem hM hZF hP hR
  have hQR := ZFSetClosure.prod_mem hM hZF hQ hR
  have hIP := productEmbedding_projectionTable_mem_zf i hM hZF hD hP hR hI
  have hJP := productEmbedding_projectionTable_mem_zf j hM hZF hD hQ hR hJ
  have hOPR := IndexedCohen.Coding.productForcingOrderTable_mem_zf hM hZF hP hR hOP hOR
  have hOQR := IndexedCohen.Coding.productForcingOrderTable_mem_zf hM hZF hQ hR hOQ hOR
  obtain ⟨G,hF,hG,hm,hgen⟩ := exists_model_generic_transport_zf hM hZF
    (productEmbedding i) (productEmbedding j)
    (productEmbedding_dense i hi) (productEmbedding_dense j hj)
    hPR hDR hQR hOPR hOQR hIP hJP F hg
  exact ⟨G,hgen,codedExtension_eq_of_dense_trace_zf
    (productEmbedding i) (productEmbedding j) hM hZF hω hDR hPR hQR
      hIP hJP hOPR hOQR F G hF hG hm,
    rightFilter_eq_of_product_trace i j F G hF hG hm,hm⟩


end TuringJump.Models.SetForcing.DenseSuborder
