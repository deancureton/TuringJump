module

public import TuringJump.Models.Reservoir.RawColumnEmbedding
public import TuringJump.Models.IndexedCohen.AdaptiveReal

/-! The designated target is the insertion of the original left raw column.
The separate reservoir is packed only into the second target coordinate. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.ReservoirActualReals
open FirstOrder SetForcing SetForcing.DenseSuborder
open IndexedCohen IndexedCohen.Coding WordPairCohenGroundEmbedding
open ReservoirRawColumnEmbedding IndexedCohenAdaptiveReal
open AdaptiveInsertionCodedForcing AdaptiveInsertionFilterReals
open CohenInsertion CohenInsertion.AdaptiveResidual
attribute [local instance] natCohenPreorder pairPreorder
attribute [local instance] ReservoirCodedForcing.triplePreorder rawProductPreorder

/-- Directedness realizes prescribed zeros as well as ones in the actual raw
column union; no chosen infinite stream is assumed. -/
theorem rawNatReal_realizes (F : Order.PFilter (CodedCondition natCohenConditionSet))
    (p : CodedCondition natCohenConditionSet) (hp : p ∈ F) :
    ∀ n b, (natConditionOrderIso.symm p).Mem n b → setReal (rawNatReal F) n = b := by
  classical
  intro n b hb
  cases b with
  | true =>
    have hm : n ∈ rawNatReal F := ⟨p,hp,hb⟩
    simp [setReal,hm]
  | false =>
    have hm : n ∉ rawNatReal F := by
      rintro ⟨q,hq,hqbit⟩
      obtain ⟨r,_,hrp,hrq⟩ := F.directed _ hp _ hq
      have hpbit := Condition.le_iff.mp (natConditionOrderIso.symm.monotone hrp) n false hb
      have hqbit := Condition.le_iff.mp (natConditionOrderIso.symm.monotone hrq) n true hqbit
      have := (natConditionOrderIso.symm r).functional n false true hpbit hqbit
      contradiction
    simp [setReal,hm]

/-- The actual two source raw columns realize every original triple prefix. -/
theorem triple_prefix_of_raw_trace
    (F : Order.PFilter (CodedCondition rawProductSet))
    (t : CodedCondition ReservoirCodedForcing.tripleSet)
    (ht : tripleCodedRawEmbedding t ∈ F) :
    let p := tripleConditionOrderIso.symm t
    WordPrefix (fun i => setReal (rawNatReal (leftFilter F)) (2*i+1)) (CohenInsertion.Reservoir.readSourceTriple p.val).1.1 ∧
    WordPrefix (fun i => setReal (rawNatReal (leftFilter F)) (2*i)) (CohenInsertion.Reservoir.readSourceTriple p.val).1.2 := by
  obtain ⟨p,rfl⟩ := tripleConditionOrderIso.surjective t
  rw [tripleCodedRawEmbedding_apply] at ht
  dsimp only
  rw [OrderIso.symm_apply_apply]
  apply ((tripleRawEmbedding_realizes_iff p
    (setReal (rawNatReal (leftFilter F))) (setReal (rawNatReal (rightFilter F)))).mp ?_).1
  constructor
  · have hp : natConditionOrderIso (tripleRawEmbedding p).1 ∈ leftFilter F :=
      ⟨natConditionOrderIso (tripleRawEmbedding p).2,ht⟩
    simpa only [OrderIso.symm_apply_apply] using rawNatReal_realizes (leftFilter F) _ hp
  · have hp : natConditionOrderIso (tripleRawEmbedding p).2 ∈ rightFilter F :=
      ⟨natConditionOrderIso (tripleRawEmbedding p).1,ht⟩
    simpa only [OrderIso.symm_apply_apply] using rawNatReal_realizes (rightFilter F) _ hp

/-- Actual decoded output of the reservoir codec; its first word is the
ordinary adaptive insertion output, with no reservoir packing. -/
theorem encoded_first_word (X : Set ℕ)
    (d : CodedCondition (ReservoirCodedForcing.sourceSet X)) :
    letI := ReservoirCodedForcing.sourcePreorder X
    let s := (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X)).symm d
    (conditionWords (ReservoirCodedForcing.encodedEmbedding X d)).1 =
      (encode (setReal X) 0 (CohenInsertion.Reservoir.readSourceTriple s.val).1.1
        (CohenInsertion.Reservoir.readSourceTriple s.val).1.2).1 := by
  let := ReservoirCodedForcing.sourcePreorder X
  obtain ⟨s,rfl⟩ := (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X)).surjective d
  dsimp only
  rw [Equiv.symm_apply_apply]
  have he : ReservoirCodedForcing.encodedEmbedding X
      (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X) s) =
      numeralConditionEquiv {n | CanonicalWordPairCode n}
        (CohenInsertion.Reservoir.encodedCodeEmbedding (setReal X) s) := by
    change numeralConditionEquiv {n | CanonicalWordPairCode n}
      (CohenInsertion.Reservoir.encodedCodeEmbedding (setReal X)
      ((numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X)).symm
        (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X) s))) = _
    rw [Equiv.symm_apply_apply]
  rw [he,conditionWords_numeralConditionEquiv]
  change (readWordPair (wordPairCode (_, _))).1 = _
  rw [readWordPair_wordPairCode]

/-- A common-source condition forces an actual prefix of insertSet of the
original raw left column, including all prescribed zero bits. -/
theorem encoded_prefix_original_insertSet (X : Set ℕ)
    (F : Order.PFilter (CodedCondition rawProductSet))
    (d : CodedCondition (ReservoirCodedForcing.sourceSet X)) :
    letI := ReservoirCodedForcing.sourcePreorder X
    tripleCodedRawEmbedding (ReservoirCodedForcing.sourceEmbedding X d) ∈ F →
    WordPrefix (setReal (insertSet X (rawNatReal (leftFilter F))))
      (conditionWords (ReservoirCodedForcing.encodedEmbedding X d)).1 := by
  let := ReservoirCodedForcing.sourcePreorder X
  obtain ⟨s,rfl⟩ := (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X)).surjective d
  intro ht
  have he : ReservoirCodedForcing.sourceEmbedding X
      (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X) s) =
      tripleConditionOrderIso (CohenInsertion.Reservoir.sourceCodeEmbedding (setReal X) s) := by
    change tripleConditionOrderIso (CohenInsertion.Reservoir.sourceCodeEmbedding (setReal X)
      ((numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X)).symm
        (numeralConditionEquiv (CohenInsertion.Reservoir.sourceDomain X) s))) = _
    rw [Equiv.symm_apply_apply]
  rw [he] at ht
  have hPrefix := triple_prefix_of_raw_trace F _ ht
  dsimp only at hPrefix
  rw [OrderIso.symm_apply_apply] at hPrefix
  rw [encoded_first_word]
  simpa only [Equiv.symm_apply_apply] using
    encode_output_prefix_insertSet X (rawNatReal (leftFilter F)) _ _ s.property.2.1
      hPrefix.1 hPrefix.2

/-- Exact designated target-real semantics. All lengths are supplied by the
ordinary target generic; traces and cofinality are actual lower transport
contracts, not an assumed stream or insertion identity. -/
theorem firstReal_eq_insertSet_original_left_zf
    {M : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (X : Set ℕ) (hX : realSet X ∈ M)
    (F : Order.PFilter (CodedCondition rawProductSet))
    (S : Order.PFilter (CodedCondition ReservoirCodedForcing.tripleSet))
    (T : Order.PFilter (CodedCondition pairSet))
    (hRaw : ∀ t, tripleCodedRawEmbedding t ∈ F ↔ t ∈ S) :
    letI := ReservoirCodedForcing.sourcePreorder X
    SourceCofinal (ReservoirCodedForcing.encodedEmbedding X) T →
    (∀ d, ReservoirCodedForcing.encodedEmbedding X d ∈ T ↔
      ReservoirCodedForcing.sourceEmbedding X d ∈ S) →
    (∀ D ∈ M, CodedDense pairSet D → ∃ p ∈ T, p.val ∈ D) →
    firstReal T = insertSet X (rawNatReal (leftFilter F)) := by
  let := ReservoirCodedForcing.sourcePreorder X
  intro hCof hMatch hg
  ext n
  obtain ⟨p,hp,hpn,_⟩ := PairWordGenericLevels.wordLengths_unbounded_of_model_generic hM hZF hw X hX T hg n
  obtain ⟨d,hd,hdp⟩ := hCof p hp
  have hn : n < (conditionWords (ReservoirCodedForcing.encodedEmbedding X d)).1.length :=
    hpn.trans_le ((conditionWords_le_iff _ _).mp hdp).1.length_le
  have hSource := encoded_prefix_original_insertSet X F d
    ((hRaw _).mpr ((hMatch d).mp hd)) n hn
  have hTarget := firstReal_prefix T _ hd n hn
  have he := hTarget.trans hSource.symm
  have ht : setReal (firstReal T) n = true ↔ setReal (insertSet X (rawNatReal (leftFilter F))) n = true := by rw [he]
  simpa only [setReal,decide_eq_true_eq] using ht

/-- Exact actual raw pair decoding, with independent designated and reservoir
words rather than a parity packing. -/
theorem rawWords_pairCodedRawEmbedding (d : CodedCondition pairSet) :
    rawProductOrderIso.symm (pairCodedRawEmbedding d) =
      (initialWordGraph (conditionWords d).1,initialWordGraph (conditionWords d).2) := by
  obtain ⟨p,rfl⟩ := pairConditionOrderIso.surjective d
  rw [pairCodedRawEmbedding_apply,OrderIso.symm_apply_apply]
  have hw : conditionWords (pairConditionOrderIso p) = readWordPair p.val :=
    conditionWords_numeralConditionEquiv p
  rw [hw]
  rfl


/-- Actual pair→raw transport identifies both designated and residual-reservoir
reals. Cofinal trace alone suffices; no stream realization, length or genericity
premise is needed for this finite-graph union comparison. -/
theorem raw_pair_reals_eq_of_cofinal_trace
    (P : Order.PFilter (CodedCondition rawProductSet))
    (K : Order.PFilter (CodedCondition pairSet))
    (hCof : SourceCofinal pairCodedRawEmbedding P)
    (hTrace : ∀ d, pairCodedRawEmbedding d ∈ P ↔ d ∈ K) :
    rawNatReal (leftFilter P) = firstReal K ∧
      rawNatReal (rightFilter P) = secondReal K := by
  constructor
  · ext n
    constructor
    · rintro ⟨p,⟨q,hpq⟩,hbit⟩
      obtain ⟨d,hd,hle⟩ := hCof _ hpq
      have hle' := rawProductOrderIso.symm.monotone hle
      rw [rawWords_pairCodedRawEmbedding,rawProductOrderIso_symm_productCondition] at hle'
      have hfirst : initialWordGraph (conditionWords d).1 ≤ natConditionOrderIso.symm p := hle'.1
      have hb := (mem_initialWordGraph _ _ _).mp (Condition.le_iff.mp hfirst n true hbit)
      exact ⟨d,(hTrace d).mp hd,hb⟩
    · rintro ⟨d,hd,hn,hbit⟩
      have hp := (hTrace d).mpr hd
      let a := (rawProductOrderIso.symm (pairCodedRawEmbedding d)).1
      let b := (rawProductOrderIso.symm (pairCodedRawEmbedding d)).2
      have hab : productCondition (natConditionOrderIso a) (natConditionOrderIso b) ∈ P := by
        change rawProductOrderIso (rawProductOrderIso.symm (pairCodedRawEmbedding d)) ∈ P
        simpa only [OrderIso.apply_symm_apply] using hp
      refine ⟨natConditionOrderIso a,⟨natConditionOrderIso b,hab⟩,?_⟩
      rw [OrderIso.symm_apply_apply]
      dsimp only [a]
      rw [rawWords_pairCodedRawEmbedding]
      exact (mem_initialWordGraph _ _ _).mpr ⟨hn,hbit⟩
  · ext n
    constructor
    · rintro ⟨q,⟨p,hpq⟩,hbit⟩
      obtain ⟨d,hd,hle⟩ := hCof _ hpq
      have hle' := rawProductOrderIso.symm.monotone hle
      rw [rawWords_pairCodedRawEmbedding,rawProductOrderIso_symm_productCondition] at hle'
      have hsecond : initialWordGraph (conditionWords d).2 ≤ natConditionOrderIso.symm q := hle'.2
      have hb := (mem_initialWordGraph _ _ _).mp (Condition.le_iff.mp hsecond n true hbit)
      exact ⟨d,(hTrace d).mp hd,hb⟩
    · rintro ⟨d,hd,hn,hbit⟩
      have hp := (hTrace d).mpr hd
      let a := (rawProductOrderIso.symm (pairCodedRawEmbedding d)).1
      let b := (rawProductOrderIso.symm (pairCodedRawEmbedding d)).2
      have hab : productCondition (natConditionOrderIso a) (natConditionOrderIso b) ∈ P := by
        change rawProductOrderIso (rawProductOrderIso.symm (pairCodedRawEmbedding d)) ∈ P
        simpa only [OrderIso.apply_symm_apply] using hp
      refine ⟨natConditionOrderIso b,⟨natConditionOrderIso a,hab⟩,?_⟩
      rw [OrderIso.symm_apply_apply]
      dsimp only [b]
      rw [rawWords_pairCodedRawEmbedding]
      exact (mem_initialWordGraph _ _ _).mpr ⟨hn,hbit⟩

end TuringJump.Models.ReservoirActualReals
