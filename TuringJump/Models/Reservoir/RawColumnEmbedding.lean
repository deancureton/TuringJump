module

public import TuringJump.Models.Reservoir.CodedForcing
public import TuringJump.Models.Cohen.WordPairGroundEmbedding

/-! Two actual raw Cohen columns for the reservoir presentation. The target
words describe separate initial-word graphs, rather than parity streams of one
packed graph. The source retains independent, possibly unbalanced prefixes. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ReservoirRawColumnEmbedding
open CohenInsertion Coding IndexedCohen IndexedCohen.Coding CohenInsertion.AdaptiveResidual
open CohenInsertion.Reservoir WordPairCohenGroundEmbedding SetForcing

/-- The finite graph of one initial word, on its original natural coordinates. -/
def initialWordGraph (s : List Bool) : Condition ℕ where
  graph := (Finset.range s.length).image (fun i => (i,s.getD i false))
  functional := by
    intro n a b ha hb
    simp only [Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at ha hb
    obtain ⟨i,hi,rfl,rfl⟩ := ha
    obtain ⟨j,hj,he,hb⟩ := hb
    subst j
    exact hb

@[simp] theorem mem_initialWordGraph (s : List Bool) (n : ℕ) (b : Bool) :
    (initialWordGraph s).Mem n b ↔ n < s.length ∧ s.getD n false = b := by
  simp [initialWordGraph,Condition.Mem]

/-- Both lengths and both Boolean values are reflected by graph extension. -/
theorem initialWordGraph_le_iff (s t : List Bool) :
    initialWordGraph t ≤ initialWordGraph s ↔ s <+: t := by
  constructor
  · intro h
    have ht (i) (hi : i < s.length) : i < t.length ∧ t.getD i false = s.getD i false :=
      (mem_initialWordGraph _ _ _).mp (h ((mem_initialWordGraph _ _ _).mpr ⟨hi,rfl⟩))
    apply (wordExtends_iff_prefix _ _).mp
    refine ⟨?_,fun i hi => (ht i hi).2⟩
    by_contra hn
    have := (ht t.length (by omega)).1
    omega
  · intro h
    apply Condition.le_iff.mpr
    intro n b hb
    obtain ⟨hn,hb⟩ := (mem_initialWordGraph _ _ _).mp hb
    exact (mem_initialWordGraph _ _ _).mpr ⟨hn.trans_le h.length_le,
      ((wordExtends_iff_prefix _ _).mpr h).2 n hn |>.trans hb⟩

theorem initialWordGraph_injective : Function.Injective initialWordGraph := by
  intro s t h
  have hs := (initialWordGraph_le_iff t s).mp (le_of_eq h)
  have ht := (initialWordGraph_le_iff s t).mp (le_of_eq h.symm)
  exact ht.eq_of_length_le hs.length_le

/-- Fill arbitrary holes while preserving every existing zero and one. -/
theorem exists_initialWordGraph_le (p : Condition ℕ) :
    ∃ s : List Bool, initialWordGraph s ≤ p := by
  let N := p.support.sup id + 1
  refine ⟨streamWord (graphCompletionBits p) N,?_⟩
  apply Condition.le_iff.mpr
  intro n b hb
  have hn : n < N := Nat.lt_succ_of_le (Finset.le_sup (f := id)
    (Condition.mem_support.mpr ⟨b,hb⟩))
  apply (mem_initialWordGraph _ _ _).mpr
  exact ⟨by simpa using hn,(streamWord_getD _ hn).trans (graphCompletionBits_eq_of_mem p n b hb)⟩

/-- Independent words are interpreted in two actual raw partial-graph columns. -/
def pairRawEmbedding : PairCodeCondition ↪o (Condition ℕ × Condition ℕ) where
  toFun p := (initialWordGraph (readWordPair p.val).1,
    initialWordGraph (readWordPair p.val).2)
  inj' p q h := by
    have he := Prod.ext (initialWordGraph_injective (congrArg Prod.fst h))
      (initialWordGraph_injective (congrArg Prod.snd h))
    exact Subtype.ext (p.property.symm.trans ((congrArg wordPairCode he).trans q.property))
  map_rel_iff' := by
    intro p q
    exact and_congr (initialWordGraph_le_iff _ _) (initialWordGraph_le_iff _ _)

theorem pairRawEmbedding_dense (p : Condition ℕ × Condition ℕ) :
    ∃ d, pairRawEmbedding d ≤ p := by
  obtain ⟨s,hs⟩ := exists_initialWordGraph_le p.1
  obtain ⟨t,ht⟩ := exists_initialWordGraph_le p.2
  refine ⟨⟨wordPairCode (s,t),congrArg wordPairCode (readWordPair_wordPairCode _)⟩,?_⟩
  change initialWordGraph (readWordPair (wordPairCode (s,t))).1 ≤ p.1 ∧
    initialWordGraph (readWordPair (wordPairCode (s,t))).2 ≤ p.2
  simpa only [readWordPair_wordPairCode] using And.intro hs ht

/-- The first raw column is the original odd-mask/even-filler graph; the
second is the independent reservoir prefix. No balance condition is imposed. -/
def tripleRawEmbedding : TripleCodeCondition ↪o (Condition ℕ × Condition ℕ) where
  toFun p := (wordPairGraph (readSourceTriple p.val).1.1 (readSourceTriple p.val).1.2,
    initialWordGraph (readSourceTriple p.val).2)
  inj' p q h := by
    have he := Prod.ext (wordPairGraph_injective (congrArg Prod.fst h))
      (initialWordGraph_injective (congrArg Prod.snd h))
    exact Subtype.ext (p.property.symm.trans ((congrArg sourceTripleCode he).trans q.property))
  map_rel_iff' := by
    intro p q
    exact (and_congr (wordPairGraph_le_iff _ _ _ _)
      (initialWordGraph_le_iff _ _)).trans and_assoc

theorem tripleRawEmbedding_dense (p : Condition ℕ × Condition ℕ) :
    ∃ d, tripleRawEmbedding d ≤ p := by
  obtain ⟨m,f,_,hmf⟩ := exists_wordPairGraph_le p.1
  obtain ⟨s,hs⟩ := exists_initialWordGraph_le p.2
  refine ⟨⟨sourceTripleCode ((m,f),s),
    congrArg sourceTripleCode (readSourceTriple_sourceTripleCode _)⟩,?_⟩
  change wordPairGraph (readSourceTriple (sourceTripleCode ((m,f),s))).1.1
    (readSourceTriple (sourceTripleCode ((m,f),s))).1.2 ≤ p.1 ∧
    initialWordGraph (readSourceTriple (sourceTripleCode ((m,f),s))).2 ≤ p.2
  simpa only [readSourceTriple_sourceTripleCode] using And.intro hmf hs

/-- Literal set-coded product of all raw natural Cohen conditions. -/
noncomputable def rawProductSet : ZFSet :=
  ZFSet.prod natCohenConditionSet natCohenConditionSet

@[instance_reducible] noncomputable def rawProductPreorder :
    Preorder (CodedCondition rawProductSet) := by
  letI := natCohenPreorder
  exact productPreorder

noncomputable def rawProductOrderIso :
    letI := rawProductPreorder
    (Condition ℕ × Condition ℕ) ≃o CodedCondition rawProductSet := by
  letI := natCohenPreorder
  letI := rawProductPreorder
  exact {
    toEquiv := (Equiv.prodCongr natConditionEquiv natConditionEquiv).trans
      (productConditionEquiv natCohenConditionSet natCohenConditionSet).symm
    map_rel_iff' := by
      intro p q
      exact (productCondition_le_iff _ _ _ _).trans
        (and_congr natConditionOrderIso.le_iff_le natConditionOrderIso.le_iff_le) }

@[simp] theorem rawProductOrderIso_val (p : Condition ℕ × Condition ℕ) :
    (rawProductOrderIso p).val =
      ZFSet.pair (natConditionCode p.1) (natConditionCode p.2) := rfl

noncomputable def pairCodedRawEmbedding :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    letI := rawProductPreorder
    CodedCondition AdaptiveInsertionCodedForcing.pairSet ↪o
      CodedCondition rawProductSet := by
  letI := AdaptiveInsertionCodedForcing.pairPreorder
  letI := rawProductPreorder
  exact (pairConditionOrderIso.symm.toOrderEmbedding.trans pairRawEmbedding).trans
    rawProductOrderIso.toOrderEmbedding

@[simp] theorem pairCodedRawEmbedding_apply (p : PairCodeCondition) :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    letI := rawProductPreorder
    pairCodedRawEmbedding (pairConditionOrderIso p) = rawProductOrderIso (pairRawEmbedding p) := by
  let := AdaptiveInsertionCodedForcing.pairPreorder
  let := rawProductPreorder
  change rawProductOrderIso (pairRawEmbedding
    (pairConditionOrderIso.symm (pairConditionOrderIso p))) = _
  rw [OrderIso.symm_apply_apply]

theorem pairCodedRawEmbedding_dense :
    letI := AdaptiveInsertionCodedForcing.pairPreorder
    letI := rawProductPreorder
    ∀ p : CodedCondition rawProductSet, ∃ d, pairCodedRawEmbedding d ≤ p := by
  let := AdaptiveInsertionCodedForcing.pairPreorder
  let := rawProductPreorder
  intro p
  obtain ⟨d,hd⟩ := pairRawEmbedding_dense (rawProductOrderIso.symm p)
  refine ⟨pairConditionOrderIso d,?_⟩
  rw [pairCodedRawEmbedding_apply]
  exact rawProductOrderIso.le_iff_le.mpr hd |>.trans_eq (rawProductOrderIso.apply_symm_apply p)

/-- Numeral realization of the ambient independent triple order. This is
literally the canonical-triple real and its transported original prefix order. -/
noncomputable def tripleConditionOrderIso :
    letI := ReservoirCodedForcing.triplePreorder
    TripleCodeCondition ≃o CodedCondition ReservoirCodedForcing.tripleSet := by
  exact @AdaptiveInsertionCodedForcing.numeralConditionOrderIso
    {n | CanonicalTripleCode n} (inferInstance : PartialOrder TripleCodeCondition).toPreorder

@[instance_reducible] noncomputable def tripleRawSourcePreorder :
    Preorder (CodedCondition ReservoirCodedForcing.tripleSet) :=
  ReservoirCodedForcing.triplePreorder

noncomputable def tripleCodedRawEmbedding :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    CodedCondition ReservoirCodedForcing.tripleSet ↪o
      CodedCondition rawProductSet := by
  letI := tripleRawSourcePreorder
  letI := rawProductPreorder
  exact (tripleConditionOrderIso.symm.toOrderEmbedding.trans tripleRawEmbedding).trans
    rawProductOrderIso.toOrderEmbedding

@[simp] theorem tripleCodedRawEmbedding_apply (p : TripleCodeCondition) :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    tripleCodedRawEmbedding (tripleConditionOrderIso p) = rawProductOrderIso (tripleRawEmbedding p) := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  change rawProductOrderIso (tripleRawEmbedding
    (tripleConditionOrderIso.symm (tripleConditionOrderIso p))) = _
  rw [OrderIso.symm_apply_apply]

theorem tripleCodedRawEmbedding_dense :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    ∀ p : CodedCondition rawProductSet, ∃ d, tripleCodedRawEmbedding d ≤ p := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  intro p
  obtain ⟨d,hd⟩ := tripleRawEmbedding_dense (rawProductOrderIso.symm p)
  refine ⟨tripleConditionOrderIso d,?_⟩
  rw [tripleCodedRawEmbedding_apply]
  exact rawProductOrderIso.le_iff_le.mpr hd |>.trans_eq (rawProductOrderIso.apply_symm_apply p)

theorem initialWordGraph_realizes_iff (s : List Bool) (G : ℕ → Bool) :
    (∀ n b, (initialWordGraph s).Mem n b → G n = b) ↔ WordPrefix G s := by
  constructor
  · intro h n hn
    exact h n _ ((mem_initialWordGraph _ _ _).mpr ⟨hn,rfl⟩)
  · intro h n b hb
    obtain ⟨hn,hb⟩ := (mem_initialWordGraph _ _ _).mp hb
    exact (h n hn).trans hb


/-- The source first column is the original G with its two parity streams,
and the source second column is the independently given reservoir. -/
theorem tripleRawEmbedding_realizes_iff (p : TripleCodeCondition) (G S : ℕ → Bool) :
    ((∀ n b, (tripleRawEmbedding p).1.Mem n b → G n = b) ∧
      (∀ n b, (tripleRawEmbedding p).2.Mem n b → S n = b)) ↔
      (WordPrefix (fun i => G (2*i+1)) (readSourceTriple p.val).1.1 ∧
        WordPrefix (fun i => G (2*i)) (readSourceTriple p.val).1.2) ∧
      WordPrefix S (readSourceTriple p.val).2 :=
  and_congr (wordPairGraph_realizes_iff _ _ _) (initialWordGraph_realizes_iff _ _)

attribute [local instance] natCohenPreorder rawProductPreorder

theorem rawProductOrderIso_symm_productCondition
    (p q : CodedCondition natCohenConditionSet) :
    rawProductOrderIso.symm (productCondition p q) =
      (natConditionOrderIso.symm p,natConditionOrderIso.symm q) := by
  change (natConditionEquiv.symm (productConditionEquiv _ _ (productCondition p q)).1,
    natConditionEquiv.symm (productConditionEquiv _ _ (productCondition p q)).2) = _
  rw [productConditionEquiv_productCondition]
  rfl

end TuringJump.Models.ReservoirRawColumnEmbedding
