module

public import TuringJump.Coding.Insertion.PrefixConeOrder
public import TuringJump.Models.DenseSuborders.NameClosure
public import TuringJump.Models.Cohen.WordPairGenericTransport
public import TuringJump.Models.Cohen.PairGenericLevels
public import TuringJump.Models.ZF.ProductIntersection
public import TuringJump.Coding.Generic.PrefixAbsorption

/-! Fixed finite prefixes of both ordinary Cohen word columns. The actual
prepend image is a cone. Generic transport uses density only below its image,
and actual recursive name translation gives equality of the full extensions. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.CohenPrefixConeTransport
open FirstOrder FirstOrder.Language SetForcing SetForcing.DenseSuborder AdaptiveInsertionCodedForcing
open AdaptiveCohenGroundTables CohenInsertion.AdaptiveResidual Coding.PrefixConeOrder
open AdaptiveInsertionFilterReals ZFPrimitiveOracleGraphs

attribute [local instance] pairPreorder

noncomputable def prepend (a b : List Bool) : CodedCondition pairSet ↪o CodedCondition pairSet :=
  @numeralConditionEmbedding {n | CanonicalWordPairCode n} {n | CanonicalWordPairCode n}
    (inferInstance : PartialOrder PairCodeCondition).toPreorder
    (inferInstance : PartialOrder PairCodeCondition).toPreorder (prependEmbedding a b)

noncomputable def prefixPoint (a b : List Bool) : CodedCondition pairSet :=
  numeralConditionEquiv {n | CanonicalWordPairCode n} (prefixCondition a b)

theorem prepend_numeral (a b : List Bool) (n : PairCodeCondition) :
    prepend a b (numeralConditionEquiv {n | CanonicalWordPairCode n} n) =
      numeralConditionEquiv {n | CanonicalWordPairCode n} (prependEmbedding a b n) := by
  change numeralConditionEquiv {n | CanonicalWordPairCode n} (prependEmbedding a b
    ((numeralConditionEquiv {n | CanonicalWordPairCode n}).symm (numeralConditionEquiv {n | CanonicalWordPairCode n} n))) = _
  rw [Equiv.symm_apply_apply]

@[simp] theorem conditionWords_prepend (a b : List Bool) (p : CodedCondition pairSet) :
    conditionWords (prepend a b p) =
      (a ++ (conditionWords p).1,b ++ (conditionWords p).2) := by
  obtain ⟨n,rfl⟩ := (numeralConditionEquiv {n | CanonicalWordPairCode n}).surjective p
  simp only [prepend_numeral,conditionWords_numeralConditionEquiv,read_prependEmbedding]

@[simp] theorem conditionWords_prefix (a b : List Bool) :
    conditionWords (prefixPoint a b) = (a,b) := by
  simp only [prefixPoint,conditionWords_numeralConditionEquiv,prefixCondition,readWordPair_wordPairCode]

theorem prepend_le_prefix (a b : List Bool) (p : CodedCondition pairSet) :
    prepend a b p ≤ prefixPoint a b := by
  rw [conditionWords_le_iff,conditionWords_prepend,conditionWords_prefix]
  exact ⟨List.prefix_append _ _,List.prefix_append _ _⟩

theorem exists_prepend_eq (a b : List Bool) (q : CodedCondition pairSet)
    (hq : q ≤ prefixPoint a b) : ∃ p, prepend a b p = q := by
  obtain ⟨n,rfl⟩ := (numeralConditionEquiv {n | CanonicalWordPairCode n}).surjective q
  have hn : @LE.le PairCodeCondition (inferInstance : PartialOrder PairCodeCondition).toLE n (prefixCondition a b) := by
    change CodeLe _ _
    have ht := (conditionWords_le_iff _ _).mp hq
    simpa only [conditionWords_numeralConditionEquiv,conditionWords_prefix,
      prefixCondition,CodeLe,readWordPair_wordPairCode] using ht
  obtain ⟨p,hp⟩ := Coding.PrefixConeOrder.exists_prepend_eq a b n hn
  refine ⟨numeralConditionEquiv {n | CanonicalWordPairCode n} p,?_⟩
  simp only [prepend_numeral,hp]

/-- In particular every strengthening of an image condition is still in the
image. This is the only target density property used. -/
theorem exists_prepend_eq_below (a b : List Bool) (p q : CodedCondition pairSet)
    (hq : q ≤ prepend a b p) : ∃ r, prepend a b r = q :=
  exists_prepend_eq a b q (le_trans hq (prepend_le_prefix a b p))

private theorem emptyReal_mem {M : ZFSet.{0}} (hM : M.IsTransitive) (hw : omega.value ∈ M) :
    realSet (∅ : Set ℕ) ∈ M := by
  have he : realSet (∅ : Set ℕ) = (finiteOrdinal 0).value := by
    ext z
    simp [realSet,finiteOrdinal_zero_value]
  rw [he]
  exact hM _ hw (finiteOrdinal_mem_omega 0)

/-- The literal prepend projection table is constructed in the original ZF
model from its actual primitive recursive numerical graph. -/
theorem prependTable_mem_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (a b : List Bool) : projectionTable (prepend a b) ∈ M := by
  rw [prepend,@projectionTable_numeralConditionEmbedding
    {n | CanonicalWordPairCode n} {n | CanonicalWordPairCode n}
    (inferInstance : PartialOrder PairCodeCondition).toPreorder
    (inferInstance : PartialOrder PairCodeCondition).toPreorder
    (prependEmbedding a b) (prependCode a b) (fun _ => rfl)]
  apply ZFNumericRelationCoding.naturalRelationGraph_mem_of_reducible_code hM hZF hw
    ∅ (emptyReal_mem hM hw)
  apply reducible_of_primrecPred
  exact (primrec_canonicalWordPairCode.comp (Primrec.fst.comp Primrec.unpair)).and
    (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
      ((primrec_prependCode a b).comp (Primrec.fst.comp Primrec.unpair)))

theorem id_cofinal (F : Order.PFilter (CodedCondition pairSet)) :
    SourceCofinal (OrderIso.refl (CodedCondition pairSet)).toOrderEmbedding F :=
  fun p hp => ⟨p,hp,le_rfl⟩

/-- Actual upward closure of the prepended source filter, in the full poset. -/
noncomputable def prependFilter (a b : List Bool)
    (F : Order.PFilter (CodedCondition pairSet)) : Order.PFilter (CodedCondition pairSet) :=
  transportFilter (OrderIso.refl _).toOrderEmbedding (prepend a b) F (id_cofinal F)


@[simp] theorem prepend_mem_prependFilter (a b : List Bool)
    (F : Order.PFilter (CodedCondition pairSet)) (p : CodedCondition pairSet) :
    prepend a b p ∈ prependFilter a b F ↔ p ∈ F :=
  mem_transportFilter_iff (OrderIso.refl _).toOrderEmbedding (prepend a b) F (id_cofinal F) p


/-- Exact union-real computation for any coordinate whose words are prepended.
Unbounded source lengths discharge totality, rather than assuming a stream. -/
theorem filterWordReal_prependFilter (a b c : List Bool)
    (F : Order.PFilter (CodedCondition pairSet))
    (W : CodedCondition pairSet → List Bool)
    (hW : ∀ p q, p ≤ q → W q <+: W p)
    (happend : ∀ p, W (prepend a b p) = c ++ W p)
    (hunbounded : ∀ N, ∃ p ∈ F, N < (W p).length) :
    filterWordReal (prependFilter a b F) W =
      Coding.BinaryGeneric.prependSet c (filterWordReal F W) := by
  classical
  ext n
  obtain ⟨p,hp,hn⟩ := hunbounded n
  have ht := filterWordReal_prefix (prependFilter a b F) W hW
    (prepend a b p) ((prepend_mem_prependFilter a b F p).mpr hp)
  rw [happend] at ht
  have htn : n < (c ++ W p).length := by simp only [List.length_append]; omega
  have he := ht n htn
  have hs := filterWordReal_prefix F W hW p hp
  by_cases hc : n < c.length
  · rw [List.getD_append _ _ _ _ hc,List.getD_eq_getElem _ _ hc] at he
    simpa only [setReal,Coding.BinaryGeneric.prependSet,
      Set.mem_ofPred_eq,dite_eq_left hc,decide_eq_true_eq] using Bool.eq_iff_iff.mp he
  · have hn' : n-c.length < (W p).length := by omega
    rw [List.getD_append_right _ _ _ _ (by omega : c.length ≤ n),← hs _ hn'] at he
    have hm : n ∈ filterWordReal (prependFilter a b F) W ↔
        n-c.length ∈ filterWordReal F W := by
      simpa only [setReal,decide_eq_true_eq] using Bool.eq_iff_iff.mp he
    simpa only [Coding.BinaryGeneric.prependSet,Set.mem_ofPred_eq,dite_eq_right hc,
      setReal,decide_eq_true_eq] using hm

/-- The designated real is exactly the prescribed finite prefix of the
original real, and the reservoir real has its own independently prescribed
prefix. Both are ordinary same-ground generic coordinate values. -/
theorem coordinateReals_prependFilter_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition pairSet))
    (hg : ∀ E ∈ M, CodedDense pairSet E → ∃ p ∈ F, p.val ∈ E) :
    firstReal (prependFilter a b F) = Coding.BinaryGeneric.prependSet a (firstReal F) ∧
    secondReal (prependFilter a b F) = Coding.BinaryGeneric.prependSet b (secondReal F) := by
  have hu := PairWordGenericLevels.wordLengths_unbounded_of_model_generic
    hM hZF hw ∅ (emptyReal_mem hM hw) F hg
  constructor
  · apply filterWordReal_prependFilter a b a F (fun p => (conditionWords p).1)
      (fun p q h => ((conditionWords_le_iff p q).mp h).1)
      (fun p => congrArg Prod.fst (conditionWords_prepend a b p))
    intro N
    obtain ⟨p,hp,h1,_⟩ := hu N
    exact ⟨p,hp,h1⟩
  · apply filterWordReal_prependFilter a b b F (fun p => (conditionWords p).2)
      (fun p q h => ((conditionWords_le_iff p q).mp h).2)
      (fun p => congrArg Prod.snd (conditionWords_prepend a b p))
    intro N
    obtain ⟨p,hp,_,h2⟩ := hu N
    exact ⟨p,hp,h2⟩

section Product
variable {R : ZFSet.{0}} [Preorder (CodedCondition R)]

/-- Prefix the designated and reservoir columns and act identically on the
entire remaining forcing factor. -/
noncomputable def productPrepend (a b : List Bool) :
    CodedCondition (ZFSet.prod pairSet R) ↪o CodedCondition (ZFSet.prod pairSet R) where
  toFun p := productCondition (prepend a b (productConditionEquiv _ _ p).1)
    (productConditionEquiv _ _ p).2
  inj' p q h := by
    have he := congrArg (productConditionEquiv pairSet R) h
    simp only [productConditionEquiv_productCondition] at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply (productConditionEquiv pairSet R).injective
    apply Prod.ext
    · exact (prepend a b).injective h1
    · exact h2
  map_rel_iff' := by
    intro p q
    change (productCondition _ _ ≤ productCondition _ _) ↔ _
    rw [productCondition_le_iff]
    exact and_congr (prepend a b).map_rel_iff Iff.rfl

@[simp] theorem productPrepend_pair (a b : List Bool)
    (p : CodedCondition pairSet) (r : CodedCondition R) :
    productPrepend a b (productCondition p r) = productCondition (prepend a b p) r := by
  change productCondition (prepend a b (productConditionEquiv _ _ (productCondition p r)).1)
    (productConditionEquiv _ _ (productCondition p r)).2 = _
  rw [productConditionEquiv_productCondition]

/-- The product map is onto every lower cone below any of its image points. -/
theorem productPrepend_lower (a b : List Bool)
    (p q : CodedCondition (ZFSet.prod pairSet R)) (hq : q ≤ productPrepend a b p) :
    ∃ r, productPrepend a b r = q := by
  obtain ⟨⟨p,s⟩,rfl⟩ := (productConditionEquiv pairSet R).symm.surjective p
  obtain ⟨⟨q,t⟩,rfl⟩ := (productConditionEquiv pairSet R).symm.surjective q
  change productCondition q t ≤ productPrepend a b (productCondition p s) at hq
  change ∃ r, productPrepend a b r = productCondition q t
  rw [productPrepend_pair,productCondition_le_iff] at hq
  obtain ⟨r,hr⟩ := exists_prepend_eq_below a b p q hq.1
  exact ⟨productCondition r t,by rw [productPrepend_pair,hr]⟩

/-- Actual product projection graph retained by one literal Separation from
retained component sets and the already constructed prepend graph. -/
theorem productPrependTable_mem_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (a b : List Bool) : projectionTable (productPrepend (R := R) a b) ∈ M := by
  have hP := pairSet_mem hM hZF hw ∅ (emptyReal_mem hM hw)
  have hT := prependTable_mem_zf hM hZF hw a b
  have hPR := ZFSetClosure.prod_mem hM hZF hP hR
  have hB := ZFSetClosure.prod_mem hM hZF hPR hPR
  let params : Fin 4 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (ZFSet.prod pairSet R) (ZFSet.prod pairSet R)⟩,hB⟩,
      ⟨⟨pairSet⟩,hP⟩,⟨⟨R⟩,hR⟩,⟨⟨projectionTable (prepend a b)⟩,hT⟩]
  -- Witnesses: p, p', r, (p,p'), (p,r), (p',r).
  let phi : membershipLanguage.Formula (Fin 4 ⊕ Unit) :=
    (memFormula (Sum.inr 0) (Sum.inl (Sum.inl 1)) ⊓
    (memFormula (Sum.inr 1) (Sum.inl (Sum.inl 1)) ⊓
    (memFormula (Sum.inr 2) (Sum.inl (Sum.inl 2)) ⊓
    (memFormula (Sum.inr 3) (Sum.inl (Sum.inl 3)) ⊓
    (pairObjectFormula (Sum.inr 0) (Sum.inr 1) (Sum.inr 3) ⊓
    (pairObjectFormula (Sum.inr 0) (Sum.inr 2) (Sum.inr 4) ⊓
    (pairObjectFormula (Sum.inr 1) (Sum.inr 2) (Sum.inr 5) ⊓
      pairObjectFormula (Sum.inr 4) (Sum.inr 5) (Sum.inl (Sum.inr ()))))))))).iExs (Fin 6)
  have hsem (x : membershipSetStructure M) :
      phi.Realize (Sum.elim params (fun _ => x)) ↔
        ∃ d : CodedCondition (ZFSet.prod pairSet R),
          x.val.value = ZFSet.pair d.val (productPrepend a b d).val := by
    simp only [phi,FirstOrder.Language.Formula.realize_iExs,
      FirstOrder.Language.Formula.realize_inf,memFormula_model,pairObjectFormula_model hM,
      Sum.elim_inl,Sum.elim_inr]
    constructor
    · rintro ⟨t,hp,hq,hr,he,hep,hu,hv,hx⟩
      let p : CodedCondition pairSet := ⟨(t 0).val.value,hp⟩
      let q : CodedCondition pairSet := ⟨(t 1).val.value,hq⟩
      let r : CodedCondition R := ⟨(t 2).val.value,hr⟩
      have hpq : prepend a b p = q :=
        (pair_mem_projectionTable _ p q).mp (hep ▸ he)
      refine ⟨productCondition p r,?_⟩
      rw [productPrepend_pair,hpq,productCondition_val,productCondition_val]
      exact hx.trans (congrArg₂ ZFSet.pair hu hv)
    · rintro ⟨d,hx⟩
      obtain ⟨⟨p,r⟩,rfl⟩ := (productConditionEquiv pairSet R).symm.surjective d
      let q := prepend a b p
      have he : ZFSet.pair p.val q.val ∈ projectionTable (prepend a b) :=
        (pair_mem_projectionTable _ p q).mpr rfl
      let t : Fin 6 → membershipSetStructure M :=
        ![⟨⟨p.val⟩,hM _ hP p.mem⟩,⟨⟨q.val⟩,hM _ hP q.mem⟩,
          ⟨⟨r.val⟩,hM _ hR r.mem⟩,⟨⟨ZFSet.pair p.val q.val⟩,hM _ hT he⟩,
          ⟨⟨(productCondition p r).val⟩,hM _ hPR (productCondition p r).mem⟩,
          ⟨⟨(productCondition q r).val⟩,hM _ hPR (productCondition q r).mem⟩]
      refine ⟨t,p.mem,q.mem,r.mem,he,rfl,rfl,rfl,?_⟩
      change x.val.value = ZFSet.pair (productCondition p r).val
        (productCondition (prepend a b p) r).val
      change x.val.value = ZFSet.pair (productCondition p r).val
        (productPrepend a b (productCondition p r)).val at hx
      simpa only [productPrepend_pair] using hx
  exact ZFSetClosure.sep_mem hM hZF phi params _ hsem

/-- Actual full-product filter, with the complement factor carried along. -/
noncomputable def productPrependFilter (a b : List Bool)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R))) :
    Order.PFilter (CodedCondition (ZFSet.prod pairSet R)) :=
  transportFilter (OrderIso.refl _).toOrderEmbedding (productPrepend a b) F
    (fun p hp => ⟨p,hp,le_rfl⟩)

theorem productPrependFilter_model_generic_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E →
      ∃ q ∈ productPrependFilter a b F, q.val ∈ E := by
  have hP := pairSet_mem hM hZF hw ∅ (emptyReal_mem hM hw)
  have hO := pairOrderTable_mem hM hZF hw ∅ (emptyReal_mem hM hw)
  have hPR := ZFSetClosure.prod_mem hM hZF hP hR
  have hOPR := product_forcingOrderTable_mem_zf hM hZF hP hR hO hOR
  have hI := WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hPR
  intro E hEM hE
  let U := downwardCode (Q := ZFSet.prod pairSet R) E
  have hUM : U ∈ M := downwardCode_mem_zf hM hZF hPR hOPR hEM
  have hPull : CodedDense (ZFSet.prod pairSet R)
      (pullbackCode (OrderIso.refl (CodedCondition (ZFSet.prod pairSet R))).toOrderEmbedding (productPrepend (R := R) a b) U) := by
    intro p
    obtain ⟨q,hq,hqU⟩ := downwardCode_dense hE (productPrepend (R := R) a b p)
    obtain ⟨r,hr⟩ := productPrepend_lower a b p q hq
    refine ⟨r,(productPrepend a b).le_iff_le.mp (hr.symm ▸ hq),?_⟩
    exact (mem_pullbackCode _ _ U r).mpr ⟨r,rfl,hr.symm ▸ hqU⟩
  obtain ⟨p,hp,hpc⟩ := hg
    (pullbackCode (OrderIso.refl (CodedCondition (ZFSet.prod pairSet R))).toOrderEmbedding (productPrepend (R := R) a b) U)
    (pullbackCode_mem_zf hM hZF _ _ hPR hPR hPR hOPR hI
      (productPrependTable_mem_zf hM hZF hw hR a b) hUM) hPull
  obtain ⟨d,hdp,hdU⟩ := (mem_pullbackCode _ _ U p).mp hpc
  change d = p at hdp
  have hdF : d ∈ F := hdp.symm ▸ hp
  obtain ⟨q,hqE,hdq⟩ := (mem_downwardCode E (productPrepend a b d)).mp hdU
  exact ⟨q,⟨d,hdF,hdq⟩,hqE⟩

/-- Equality of the entire extensions includes the untouched complement,
rather than merely the extension generated by the selected columns. -/
theorem codedExtension_productPrependFilter_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R))) :
    codedExtension M {p | p ∈ genericFilterSet _ F} =
      codedExtension M {q | q ∈ genericFilterSet _ (productPrependFilter a b F)} := by
  have hP := pairSet_mem hM hZF hw ∅ (emptyReal_mem hM hw)
  have hO := pairOrderTable_mem hM hZF hw ∅ (emptyReal_mem hM hw)
  have hPR := ZFSetClosure.prod_mem hM hZF hP hR
  have hOPR := product_forcingOrderTable_mem_zf hM hZF hP hR hO hOR
  let hc : SourceCofinal (OrderIso.refl (CodedCondition (ZFSet.prod pairSet R))).toOrderEmbedding F :=
    fun p hp => ⟨p,hp,le_rfl⟩
  exact codedExtension_eq_of_dense_trace_zf (OrderIso.refl _).toOrderEmbedding (productPrepend a b)
    hM hZF hw hPR hPR hPR
    (WordPairCohenGenericTransport.identityProjectionTable_mem_zf hM hZF hPR)
    (productPrependTable_mem_zf hM hZF hw hR a b) hOPR hOPR F (productPrependFilter a b F)
    hc (transportFilter_cofinal _ _ F hc) (mem_transportFilter_iff _ _ F hc)

/-- The protected factor filter is literally unchanged. Thus every raw name
on the complementary coordinates has exactly the same value. -/
theorem rightFilter_productPrependFilter (a b : List Bool)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R))) :
    rightFilter (productPrependFilter a b F) = rightFilter F := by
  ext r
  constructor
  · rintro ⟨p,d,hd,hdpr⟩
    obtain ⟨⟨q,s⟩,rfl⟩ := (productConditionEquiv pairSet R).symm.surjective d
    change productPrepend a b (productCondition q s) ≤ productCondition p r at hdpr
    rw [productPrepend_pair,productCondition_le_iff] at hdpr
    exact ⟨q,Order.PFilter.mem_of_le
      ((productCondition_le_iff _ _ _ _).mpr ⟨le_rfl,hdpr.2⟩) hd⟩
  · rintro ⟨p,hp⟩
    exact ⟨prepend a b p,productCondition p r,hp,by
      change productPrepend a b (productCondition p r) ≤ productCondition (prepend a b p) r
      rw [productPrepend_pair]⟩

theorem leftFilter_productPrependFilter (a b : List Bool)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R))) :
    leftFilter (productPrependFilter a b F) = prependFilter a b (leftFilter F) := by
  ext p
  constructor
  · rintro ⟨r,d,hd,hdpr⟩
    obtain ⟨⟨q,s⟩,rfl⟩ := (productConditionEquiv pairSet R).symm.surjective d
    change productPrepend a b (productCondition q s) ≤ productCondition p r at hdpr
    rw [productPrepend_pair,productCondition_le_iff] at hdpr
    exact ⟨q,⟨s,hd⟩,hdpr.1⟩
  · rintro ⟨q,⟨r,hr⟩,hqp⟩
    exact ⟨r,productCondition q r,hr,by
      change productPrepend a b (productCondition q r) ≤ productCondition p r
      rw [productPrepend_pair,productCondition_le_iff]
      exact ⟨hqp,le_rfl⟩⟩


/-- Both actual prepended reals in full context, with the source ordinary
genericity deriving the coordinate totality in the original ground. -/
theorem product_coordinateReals_prependFilter_zf {M : ZFSet.{0}} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hR : R ∈ M) (a b : List Bool)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ F, p.val ∈ E) :
    firstReal (leftFilter (productPrependFilter a b F)) =
      Coding.BinaryGeneric.prependSet a (firstReal (leftFilter F)) ∧
    secondReal (leftFilter (productPrependFilter a b F)) =
      Coding.BinaryGeneric.prependSet b (secondReal (leftFilter F)) := by
  rw [leftFilter_productPrependFilter]
  exact coordinateReals_prependFilter_zf hM hZF hw a b (leftFilter F)
    (leftFilter_model_generic_zf hM hZF hR F hg)

/-- The strengthened finite condition is genuinely in the transported filter,
with any requested protected-factor condition already in the source filter. -/
theorem prefix_product_mem (a b : List Bool)
    (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (r : CodedCondition R) (hr : r ∈ rightFilter F) :
    productCondition (prefixPoint a b) r ∈ productPrependFilter a b F := by
  obtain ⟨p,hp⟩ := hr
  refine ⟨productCondition p r,hp,?_⟩
  change productPrepend a b (productCondition p r) ≤ productCondition (prefixPoint a b) r
  rw [productPrepend_pair,productCondition_le_iff]
  exact ⟨prepend_le_prefix a b p,le_rfl⟩

/-- Complete same-ground, full-context finite-cylinder absorption. Both word
prefixes are arbitrary; an empty reservoir prefix gives the one-column case.
The protected factor stays literally equal, hence all its names keep their
values. There are no genericity, name-closure or table-retention fields. -/
theorem exists_product_prefix_generic_same_extension_zf {M : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hR : R ∈ M) (hOR : forcingOrderTable (P := R) ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)))
    (hg : ∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition (ZFSet.prod pairSet R)),
      (∀ E ∈ M, CodedDense (ZFSet.prod pairSet R) E → ∃ q ∈ G, q.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {q | q ∈ genericFilterSet _ G} ∧
      rightFilter G = rightFilter F ∧
      firstReal (leftFilter G) = Coding.BinaryGeneric.prependSet a (firstReal (leftFilter F)) ∧
      secondReal (leftFilter G) = Coding.BinaryGeneric.prependSet b (secondReal (leftFilter F)) ∧
      ∀ r ∈ rightFilter F, productCondition (prefixPoint a b) r ∈ G := by
  obtain ⟨hfirst,hsecond⟩ := product_coordinateReals_prependFilter_zf hM hZF hw hR a b F hg
  exact ⟨productPrependFilter a b F,
    productPrependFilter_model_generic_zf hM hZF hw hR hOR a b F hg,
    codedExtension_productPrependFilter_zf hM hZF hw hR hOR a b F,
    rightFilter_productPrependFilter a b F,hfirst,hsecond,prefix_product_mem a b F⟩

end Product

end TuringJump.Models.CohenPrefixConeTransport
