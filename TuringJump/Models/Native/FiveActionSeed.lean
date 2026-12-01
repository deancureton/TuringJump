module

public import TuringJump.Models.IndexedCohen.RestrictionTransport
public import TuringJump.Models.IndexedCohen.SeedColumns
public import TuringJump.Models.IndexedCohen.VariableInsertionTransport
public import TuringJump.Models.IndexedCohen.PrefixSwapTransport
public import TuringJump.Models.IndexedCohen.FiberReindexing
public import TuringJump.Coding.Native.ForcedMeetRealization

/-! Actual initial seed coordinates and their ordinary-generic presentations.
The source is the original even half, with companions in quarters one and three.
The source is a new generic real, not a real of the ground model. -/

@[expose] public section
namespace TuringJump.Models.Native.FiveActionSeed
open FirstOrder SetForcing IndexedCohen IndexedCohen.Coding
open IndexedCohenAdaptiveReal IndexedCohenSeedColumns
open CohenInsertion Coding

/-- The two insertion pairs are proper subcolumns of the same whole fiber. -/
theorem seedPair_disjoint {I : ZFSet} (j : ℕ ↪ I) (b : Bool) :
    ColumnsDisjoint (halfColumn j false) (halfColumn (halfColumn j true) b) := by
  intro n m h
  have he := j.injective h
  simp only [Bool.toNat_false,Nat.add_zero] at he
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] at he <;> omega

/-- The whole-fiber complement is contained in either proper-pair complement. -/
theorem wholeComplement_subset_seedPair {I : ZFSet} (j : ℕ ↪ I) (b : Bool) :
    twoColumnComplement (halfColumn j false) (halfColumn j true) ⊆
      twoColumnComplement (halfColumn j false) (halfColumn (halfColumn j true) b) := by
  intro i hi
  refine ⟨hi.1,?_⟩
  rintro ⟨n,rfl⟩
  exact hi.2 ⟨2*n+b.toNat,rfl⟩

/-- The selected quarter is precisely the original companion, including bits. -/
theorem quarter_odd_eq {I : ZFSet} (j : ℕ ↪ I) (b : Bool) :
    FiberReindexing.quarter j (if b then 3 else 1) =
      halfColumn (halfColumn j true) b := by
  apply DFunLike.ext
  intro n
  change j (4*n+(if b then 3 else 1 : Fin 4).val) = j (2*(2*n+b.toNat)+1)
  congr 1
  cases b <;> simp <;> omega

/-- Insertion itself is constructed from the original two variable coordinates.
No source membership in the ground, program law, or representation is assumed. -/
theorem exists_seed_insertion_generic {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (b : Bool)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement (halfColumn j false)
        (halfColumn (halfColumn j true) b)) H =
        restrictedPFilter (twoColumnComplement (halfColumn j false)
          (halfColumn (halfColumn j true) b)) F ∧
      indexedColumnReal (halfColumn j false) H =
        insertSet (seedSourceReal j F)
          (if b then seedRightReal j F else seedLeftReal j F) := by
  obtain ⟨hEven,hOdd⟩ := seedColumn_data_mem_zf hM hZF hw hI hP j hj
  obtain ⟨H,hgH,hN,hRest,hValue⟩ :=
    IndexedCohenVariableInsertionTransport.exists_indexed_variable_insertion_zf
      hM hZF hw hI hP hO (halfColumn j false) (halfColumn (halfColumn j true) b)
      (seedPair_disjoint j b) hEven.1 (hOdd b).1 F hg
  refine ⟨H,hgH,hN,hRest,?_⟩
  cases b <;> simpa only [Bool.false_eq_true,ite_false,ite_true,
    seedSourceReal,seedLeftReal,seedRightReal] using hValue


/-- Whole-half prefixing restores every selected program bit, including bits
outside the proper insertion pair. Its input is an actual ordinary generic. -/
theorem exists_prefixed_source_generic {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (ha : ReservoirRawColumnEmbedding.initialWordGraph a ≤
      columnProjection (halfColumn j false) ((orderEquiv I).symm q))
    (hb : ReservoirRawColumnEmbedding.initialWordGraph b ≤
      columnProjection (halfColumn j true) ((orderEquiv I).symm q)) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧ q ∈ H ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) H =
        restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F ∧
      indexedColumnReal (halfColumn j false) H =
        BinaryGeneric.prependSet a (seedSourceReal j F) := by
  have hEven := halfColumn_indexGraph_mem_zf hM hZF hw hI j hj false
  have hOdd := halfColumn_indexGraph_mem_zf hM hZF hw hI j hj true
  obtain ⟨H,hgH,hqH,hN,hRest,hFirst,_,_⟩ :=
    IndexedCohenPrefixSwapTransport.exists_indexed_prefix_swap_through_complement_zf
      hM hZF hw hI hP hO (halfColumn j false) (halfColumn j true)
      (columnsDisjoint_halfColumn j) hEven hOdd false a b F hg q hq ha hb
  exact ⟨H,hgH,hqH,hN,hRest,hFirst⟩


/-- Both whole halves exhaust the fiber; the complement is literally off J. -/
theorem wholeComplement_eq {I : ZFSet} (j : ℕ ↪ I) :
    twoColumnComplement (halfColumn j false) (halfColumn j true) =
      (Set.range j)ᶜ := by
  ext i
  constructor
  · intro hi
    rintro ⟨n,rfl⟩
    by_cases hn : n % 2 = 0
    · apply hi.1
      exact ⟨n/2,congrArg j (by change 2*(n/2)+0 = n; omega)⟩
    · apply hi.2
      exact ⟨n/2,congrArg j (by change 2*(n/2)+1 = n; omega)⟩
  · intro hi
    constructor <;> rintro ⟨n,rfl⟩
    · exact hi ⟨2*n,rfl⟩
    · exact hi ⟨2*n+1,rfl⟩

/-- The actual quarter reindexing fixes the entire off-fiber filter. -/
theorem restrictedPFilter_eq_of_quarter_trace {I : ZFSet}
    (j : ℕ ↪ I) (r : Fin 4)
    (F H : Order.PFilter (CodedCondition (conditionSet I)))
    (htrace : ∀ p, FiberReindexing.codedEquiv j r p ∈ H ↔ p ∈ F) :
    restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) H =
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F := by
  apply Order.PFilter.ext
  apply Set.ext
  intro p
  change includeRestricted _ p ∈ H ↔ includeRestricted _ p ∈ F
  let q := includeRestricted (twoColumnComplement (halfColumn j false) (halfColumn j true)) p
  have hc : code ((orderEquiv I).symm q) = p.val :=
    congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply q)
  have hs : (↑((orderEquiv I).symm q).support : Set I) ⊆ (Set.range j)ᶜ := by
    rw [← wholeComplement_eq]
    apply code_mem_restrictedConditionSet.mp
    rw [hc]
    exact p.mem
  have he := FiberReindexing.conditionEquiv_eq_of_off_fiber j r
    ((orderEquiv I).symm q) hs
  have hfixed : FiberReindexing.codedEquiv j r q = q := by
    rw [← (orderEquiv I).apply_symm_apply q,FiberReindexing.codedEquiv_code,he]
  simpa only [hfixed] using htrace q

/-- A companion quarter is actually re-presented in the fixed program half,
with the same full extension and exact whole-fiber complement. -/
theorem exists_seed_companion_generic {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M) (b : Bool)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
      (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧
      codedExtension M {p | p ∈ genericFilterSet _ F} =
        codedExtension M {p | p ∈ genericFilterSet _ H} ∧
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) H =
        restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F ∧
      indexedColumnReal (halfColumn j false) H =
        (if b then seedRightReal j F else seedLeftReal j F) := by
  obtain ⟨H,hgH,hN,_,_,htrace,hValue,_⟩ :=
    FiberReindexing.exists_quarter_reindexed_generic_zf hM hZF hw hI hP
      ((orderTable_eq_forcingOrderTable I).symm ▸ hO) j hj
      (if b then 3 else 1) F hg
  refine ⟨H,hgH,hN,restrictedPFilter_eq_of_quarter_trace j _ F H htrace,?_⟩
  rw [eval_columnName_eq_realSet_indexedColumnReal,
    eval_columnName_eq_realSet_indexedColumnReal,quarter_odd_eq] at hValue
  have hReal := congrArg setTrace hValue
  simp only [setTrace_realSet] at hReal
  cases b <;> exact hReal


/-- A concrete ordinary-generic program presentation in the original full
extension. This predicate specifies the constructed output, not an input seed. -/
def ProgramPresentation {I : ZFSet} (M : ZFSet) (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (q : CodedCondition (conditionSet I)) (a : List Bool) (Z : Set ℕ) : Prop :=
  ∃ H : Order.PFilter (CodedCondition (conditionSet I)),
    (∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ H, p.val ∈ E) ∧ q ∈ H ∧
    codedExtension M {p | p ∈ genericFilterSet _ F} =
      codedExtension M {p | p ∈ genericFilterSet _ H} ∧
    restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) H =
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F ∧
    indexedColumnReal (halfColumn j false) H = BinaryGeneric.prependSet a Z

/-- Restore the selected program condition after an actual re-presentation.
Both prefixes concern the whole original halves, not just the changed pair. -/
theorem presentation_of_represented_generic {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (a b : List Bool) (F U : Order.PFilter (CodedCondition (conditionSet I)))
    (hgU : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ U, p.val ∈ E)
    (hN : codedExtension M {p | p ∈ genericFilterSet _ F} =
      codedExtension M {p | p ∈ genericFilterSet _ U})
    (hRest : restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) U =
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (ha : ReservoirRawColumnEmbedding.initialWordGraph a ≤
      columnProjection (halfColumn j false) ((orderEquiv I).symm q))
    (hb : ReservoirRawColumnEmbedding.initialWordGraph b ≤
      columnProjection (halfColumn j true) ((orderEquiv I).symm q))
    (Z : Set ℕ) (hZ : indexedColumnReal (halfColumn j false) U = Z) :
    ProgramPresentation M j F q a Z := by
  have hqU : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) U := by
    rw [hRest]
    exact hq
  obtain ⟨H,hgH,hqH,hNU,hRestU,hValue⟩ := exists_prefixed_source_generic
    hM hZF hw hI hP hO j hj a b U hgU q hqU ha hb
  exact ⟨H,hgH,hqH,hN.trans hNU,hRestU.trans hRest,by
    simpa only [seedSourceReal,hZ] using hValue⟩

/-- The original source and both original quarter companions have actual
presentations through the same q with the same original prefix a. -/
theorem exists_seed_point_presentations {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (ha : ReservoirRawColumnEmbedding.initialWordGraph a ≤
      columnProjection (halfColumn j false) ((orderEquiv I).symm q))
    (hb : ReservoirRawColumnEmbedding.initialWordGraph b ≤
      columnProjection (halfColumn j true) ((orderEquiv I).symm q)) :
    ProgramPresentation M j F q a (seedSourceReal j F) ∧
      ∀ d : Bool, ProgramPresentation M j F q a
        (if d then seedRightReal j F else seedLeftReal j F) := by
  constructor
  · exact exists_prefixed_source_generic hM hZF hw hI hP hO j hj a b F hg q hq ha hb
  · intro d
    obtain ⟨U,hgU,hN,hRest,hValue⟩ := exists_seed_companion_generic
      hM hZF hw hI hP hO j hj d F hg
    exact presentation_of_represented_generic hM hZF hw hI hP hO j hj a b F U
      hgU hN hRest q hq ha hb _ hValue


/-- Both variable-source insertions are actually prefixed on the whole halves,
so every bit of q is restored while its off-whole restriction stays fixed. -/
theorem exists_seed_insertion_presentations {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (ha : ReservoirRawColumnEmbedding.initialWordGraph a ≤
      columnProjection (halfColumn j false) ((orderEquiv I).symm q))
    (hb : ReservoirRawColumnEmbedding.initialWordGraph b ≤
      columnProjection (halfColumn j true) ((orderEquiv I).symm q))
    (d : Bool) :
    ProgramPresentation M j F q a (insertSet (seedSourceReal j F)
      (if d then seedRightReal j F else seedLeftReal j F)) := by
  obtain ⟨U,hgU,hN,hRest,hValue⟩ := exists_seed_insertion_generic
    hM hZF hw hI hP hO j hj d F hg
  have hWhole := restrictedPFilter_eq_of_subset (wholeComplement_subset_seedPair j d) U F hRest
  exact presentation_of_represented_generic hM hZF hw hI hP hO j hj a b F U
    hgU hN hWhole q hq ha hb _ hValue

/-- The five actual arguments, all read from one original generic. -/
def seedInputs {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Set (Set ℕ) :=
  {seedSourceReal j F,seedLeftReal j F,seedRightReal j F,
    insertSet (seedSourceReal j F) (seedLeftReal j F),
    insertSet (seedSourceReal j F) (seedRightReal j F)}

/-- All five presentations are constructed from the original ordinary F.
Only q's literal off-whole projection is anchored in F; no five action laws,
program evaluations, desired native map, or old source are assumptions. -/
theorem exists_five_program_presentations {M I : ZFSet.{0}}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hw : omega.value ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (hO : forcingOrderTable (P := conditionSet I) ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (a b : List Bool) (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (q : CodedCondition (conditionSet I))
    (hq : projectCondition (twoColumnComplement (halfColumn j false) (halfColumn j true)) q ∈
      restrictedPFilter (twoColumnComplement (halfColumn j false) (halfColumn j true)) F)
    (ha : ReservoirRawColumnEmbedding.initialWordGraph a ≤
      columnProjection (halfColumn j false) ((orderEquiv I).symm q))
    (hb : ReservoirRawColumnEmbedding.initialWordGraph b ≤
      columnProjection (halfColumn j true) ((orderEquiv I).symm q)) :
    ∀ Z ∈ seedInputs j F, ProgramPresentation M j F q a Z := by
  obtain ⟨hSource,hPoints⟩ := exists_seed_point_presentations
    hM hZF hw hI hP hO j hj a b F hg q hq ha hb
  have hInserts := exists_seed_insertion_presentations
    hM hZF hw hI hP hO j hj a b F hg q hq ha hb
  intro Z hZ
  simp only [seedInputs,Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl
  · exact hSource
  · exact hPoints false
  · exact hPoints true
  · exact hInserts false
  · exact hInserts true

end TuringJump.Models.Native.FiveActionSeed
