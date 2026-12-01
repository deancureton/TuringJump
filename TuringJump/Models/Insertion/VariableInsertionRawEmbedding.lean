module

public import TuringJump.Models.Reservoir.RawColumnEmbedding
public import TuringJump.Models.IndexedCohen.AdaptiveReal
public import TuringJump.Models.Insertion.VariableInsertionFilterReals

/-! The independent-source triple `((mask, source), filler)` in two literal
raw Cohen columns. The first column is the source; the second is the insertion
stream, with mask on odd coordinates and filler on even coordinates. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.VariableInsertionRawEmbedding
open CohenInsertion Coding IndexedCohen IndexedCohen.Coding CohenInsertion.AdaptiveResidual
open CohenInsertion.Reservoir WordPairCohenGroundEmbedding SetForcing
open ReservoirRawColumnEmbedding

/-- Total reader, with no balancing or legality restriction on the three words. -/
def sourceGraphs (k : ℕ) : Condition ℕ × Condition ℕ :=
  (initialWordGraph (readSourceTriple k).1.2,
    wordPairGraph (readSourceTriple k).1.1 (readSourceTriple k).2)

/-- Source first, original mask/filler stream second. -/
def sourceRawEmbedding : TripleCodeCondition ↪o (Condition ℕ × Condition ℕ) where
  toFun p := sourceGraphs p.val
  inj' p q h := by
    have hs := initialWordGraph_injective (congrArg Prod.fst h)
    have hmf : ((readSourceTriple p.val).1.1, (readSourceTriple p.val).2) =
        ((readSourceTriple q.val).1.1, (readSourceTriple q.val).2) :=
      wordPairGraph_injective (congrArg Prod.snd h)
    have hm := congrArg (fun t : List Bool × List Bool => t.1) hmf
    have hf := congrArg (fun t : List Bool × List Bool => t.2) hmf
    have he : readSourceTriple p.val = readSourceTriple q.val :=
      Prod.ext (Prod.ext hm hs) hf
    exact Subtype.ext (p.property.symm.trans ((congrArg sourceTripleCode he).trans q.property))
  map_rel_iff' := by
    intro p q
    change (initialWordGraph (readSourceTriple p.val).1.2 ≤
      initialWordGraph (readSourceTriple q.val).1.2 ∧
      wordPairGraph (readSourceTriple p.val).1.1 (readSourceTriple p.val).2 ≤
      wordPairGraph (readSourceTriple q.val).1.1 (readSourceTriple q.val).2) ↔
      (_ ∧ _ ∧ _)
    rw [initialWordGraph_le_iff, wordPairGraph_le_iff]
    tauto

/-- Arbitrary finite holes and both Boolean assignments extend to this image. -/
theorem sourceRawEmbedding_dense (p : Condition ℕ × Condition ℕ) :
    ∃ d, sourceRawEmbedding d ≤ p := by
  obtain ⟨s,hs⟩ := exists_initialWordGraph_le p.1
  obtain ⟨m,f,_,hmf⟩ := exists_wordPairGraph_le p.2
  refine ⟨⟨sourceTripleCode ((m,s),f),
    congrArg sourceTripleCode (readSourceTriple_sourceTripleCode _)⟩,?_⟩
  change initialWordGraph (readSourceTriple (sourceTripleCode ((m,s),f))).1.2 ≤ p.1 ∧
    wordPairGraph (readSourceTriple (sourceTripleCode ((m,s),f))).1.1
      (readSourceTriple (sourceTripleCode ((m,s),f))).2 ≤ p.2
  simpa only [readSourceTriple_sourceTripleCode] using And.intro hs hmf

noncomputable def sourceCodedRawEmbedding :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    CodedCondition ReservoirCodedForcing.tripleSet ↪o CodedCondition rawProductSet := by
  letI := tripleRawSourcePreorder
  letI := rawProductPreorder
  exact (tripleConditionOrderIso.symm.toOrderEmbedding.trans sourceRawEmbedding).trans
    rawProductOrderIso.toOrderEmbedding

@[simp] theorem sourceCodedRawEmbedding_apply (p : TripleCodeCondition) :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    sourceCodedRawEmbedding (tripleConditionOrderIso p) =
      rawProductOrderIso (sourceRawEmbedding p) := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  change rawProductOrderIso (sourceRawEmbedding
    (tripleConditionOrderIso.symm (tripleConditionOrderIso p))) = _
  rw [OrderIso.symm_apply_apply]

theorem sourceCodedRawEmbedding_dense :
    letI := tripleRawSourcePreorder
    letI := rawProductPreorder
    ∀ p : CodedCondition rawProductSet, ∃ d, sourceCodedRawEmbedding d ≤ p := by
  let := tripleRawSourcePreorder
  let := rawProductPreorder
  intro p
  obtain ⟨d,hd⟩ := sourceRawEmbedding_dense (rawProductOrderIso.symm p)
  refine ⟨tripleConditionOrderIso d,?_⟩
  rw [sourceCodedRawEmbedding_apply]
  exact rawProductOrderIso.le_iff_le.mpr hd |>.trans_eq (rawProductOrderIso.apply_symm_apply p)


open SetForcing.DenseSuborder IndexedCohenAdaptiveReal
open VariableInsertionFilterReals
open ReservoirFilterReals (sourceWords)
attribute [local instance] natCohenPreorder rawProductPreorder tripleRawSourcePreorder

/-- Decoding the map yields the source word and the original insertion stream. -/
theorem rawWords_sourceCodedRawEmbedding
    (d : CodedCondition ReservoirCodedForcing.tripleSet) :
    rawProductOrderIso.symm (sourceCodedRawEmbedding d) =
      (initialWordGraph (sourceWords d).1.2,
        wordPairGraph (sourceWords d).1.1 (sourceWords d).2) := by
  obtain ⟨p,rfl⟩ := tripleConditionOrderIso.surjective d
  rw [sourceCodedRawEmbedding_apply,OrderIso.symm_apply_apply]
  have hw : sourceWords (tripleConditionOrderIso p) = readSourceTriple p.val :=
    ReservoirFilterReals.sourceWords_numeralConditionEquiv p
  rw [hw]
  rfl


private theorem raw_reals_eq_graph_unions
    (P : Order.PFilter (CodedCondition rawProductSet))
    (K : Order.PFilter (CodedCondition ReservoirCodedForcing.tripleSet))
    (hCof : SourceCofinal sourceCodedRawEmbedding P)
    (hTrace : ∀ d, sourceCodedRawEmbedding d ∈ P ↔ d ∈ K) :
    rawNatReal (leftFilter P) =
      {n | ∃ d ∈ K, (initialWordGraph (sourceWords d).1.2).Mem n true} ∧
    rawNatReal (rightFilter P) =
      {n | ∃ d ∈ K, (wordPairGraph (sourceWords d).1.1 (sourceWords d).2).Mem n true} := by
  constructor
  · ext n
    constructor
    · rintro ⟨p,⟨q,hpq⟩,hbit⟩
      obtain ⟨d,hd,hle⟩ := hCof _ hpq
      have hle' := rawProductOrderIso.symm.monotone hle
      rw [rawWords_sourceCodedRawEmbedding,rawProductOrderIso_symm_productCondition] at hle'
      exact ⟨d,(hTrace d).mp hd,Condition.le_iff.mp hle'.1 n true hbit⟩
    · rintro ⟨d,hd,hbit⟩
      have hp := (hTrace d).mpr hd
      let a := (rawProductOrderIso.symm (sourceCodedRawEmbedding d)).1
      let b := (rawProductOrderIso.symm (sourceCodedRawEmbedding d)).2
      have hab : productCondition (natConditionOrderIso a) (natConditionOrderIso b) ∈ P := by
        change rawProductOrderIso (rawProductOrderIso.symm (sourceCodedRawEmbedding d)) ∈ P
        simpa only [OrderIso.apply_symm_apply] using hp
      refine ⟨natConditionOrderIso a,⟨natConditionOrderIso b,hab⟩,?_⟩
      rw [OrderIso.symm_apply_apply]
      dsimp only [a]
      rw [rawWords_sourceCodedRawEmbedding]
      exact hbit
  · ext n
    constructor
    · rintro ⟨q,⟨p,hpq⟩,hbit⟩
      obtain ⟨d,hd,hle⟩ := hCof _ hpq
      have hle' := rawProductOrderIso.symm.monotone hle
      rw [rawWords_sourceCodedRawEmbedding,rawProductOrderIso_symm_productCondition] at hle'
      exact ⟨d,(hTrace d).mp hd,Condition.le_iff.mp hle'.2 n true hbit⟩
    · rintro ⟨d,hd,hbit⟩
      have hp := (hTrace d).mpr hd
      let a := (rawProductOrderIso.symm (sourceCodedRawEmbedding d)).1
      let b := (rawProductOrderIso.symm (sourceCodedRawEmbedding d)).2
      have hab : productCondition (natConditionOrderIso a) (natConditionOrderIso b) ∈ P := by
        change rawProductOrderIso (rawProductOrderIso.symm (sourceCodedRawEmbedding d)) ∈ P
        simpa only [OrderIso.apply_symm_apply] using hp
      refine ⟨natConditionOrderIso b,⟨natConditionOrderIso a,hab⟩,?_⟩
      rw [OrderIso.symm_apply_apply]
      dsimp only [b]
      rw [rawWords_sourceCodedRawEmbedding]
      exact hbit

/-- Actual cofinal trace identifies both original raw column reals. There is
no genericity, length, stream realization, or ground-membership premise. -/
theorem raw_source_reals_eq_of_cofinal_trace
    (P : Order.PFilter (CodedCondition rawProductSet))
    (K : Order.PFilter (CodedCondition ReservoirCodedForcing.tripleSet))
    (hCof : SourceCofinal sourceCodedRawEmbedding P)
    (hTrace : ∀ d, sourceCodedRawEmbedding d ∈ P ↔ d ∈ K) :
    variableSourceReal K = rawNatReal (leftFilter P) ∧
      variableMaskStream K = rawNatReal (rightFilter P) := by
  obtain ⟨hY,hG⟩ := raw_reals_eq_graph_unions P K hCof hTrace
  constructor
  · rw [hY]
    ext n
    simp only [variableSourceReal,ReservoirFilterReals.fillerReal,
      ReservoirFilterReals.coordinateReal,Set.mem_ofPred_eq,mem_initialWordGraph]
  · rw [hG]
    ext n
    have hn := Nat.mod_add_div n 2
    have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hr with he | he
    · have hn' : n = 2 * (n / 2) := by omega
      rw [hn']
      simp [variableMaskStream,setJoin,ReservoirFilterReals.spareReal,
        ReservoirFilterReals.coordinateReal,mem_wordPairGraph_even,Nat.bodd_mul,Nat.div2_val]
    · have hn' : n = 2 * (n / 2) + 1 := by omega
      rw [hn']
      simp [variableMaskStream,setJoin,ReservoirFilterReals.maskReal,
        ReservoirFilterReals.coordinateReal,mem_wordPairGraph_odd,Nat.bodd_mul,Nat.div2_val, Nat.add_div]

end TuringJump.Models.VariableInsertionRawEmbedding
