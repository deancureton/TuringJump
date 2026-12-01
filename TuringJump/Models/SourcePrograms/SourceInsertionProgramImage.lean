module

public import TuringJump.Models.SourcePrograms.SourceNativeMapRealization
public import TuringJump.Models.Canonical.TwoColumnGraphTransport
public import TuringJump.Models.Native.GraphProgramTransport
public import TuringJump.Models.SourcePrograms.SourceColumnPrefix
public import TuringJump.Models.IndexedCohen.ReservoirPrefixTransport

/-! Realize the selected source program on a re-presented column and transport
its image to a fixed native automorphism. The construction derives the
re-presentation rather than assuming the program law. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing
open CohenProgramImageForcing ZFNativeDegreeIdeal

/-- Chosen once from the original source condition, before later hulls. -/
noncomputable def chosenSourceColumnPrefix {K : ZFSet} (j : ℕ ↪ K)
    (p : CodedCondition (conditionSet K)) : List Bool :=
  Classical.choose (exists_column_prefix_uniform_collapse K j ((orderEquiv K).symm p))


/-- The once selected source word is a bound in every later suitable hull. -/
theorem chosenSourceColumnPrefix_moving_le
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (I P : S)
    (hP : P.val.value = conditionSet I.val.value)
    (j : ℕ ↪ I.val.value) (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)
    (p : HullCondition S P.val.value) :
    ReservoirRawColumnEmbedding.initialWordGraph
      (chosenSourceColumnPrefix j (conditionEquivOfEq hP p.val)) ≤
      columnProjection (collapsedColumnEmbedding e I j hj)
        ((orderEquiv (collapseElement e I)).symm
          (movingIndexedCohenConditionOrderIso e hn I P hP p)) := by
  let source := (orderEquiv I.val.value).symm (conditionEquivOfEq hP p.val)
  let target := (orderEquiv (collapseElement e I)).symm
    (movingIndexedCohenConditionOrderIso e hn I P hP p)
  have hSource : (hullConditionElement p).val.value = code source :=
    (congrArg CodedCondition.val ((orderEquiv I.val.value).apply_symm_apply (conditionEquivOfEq hP p.val))).symm
  have hTarget : code target = collapseElement e (hullConditionElement p) :=
    congrArg CodedCondition.val ((orderEquiv (collapseElement e I)).apply_symm_apply _)
  exact (Classical.choose_spec (exists_column_prefix_uniform_collapse I.val.value j source)).2
    e hn I.property hj (hullConditionElement p) hSource target hTarget

/-- An output package, not an existence assumption: one actual native map,
whole old agreement, and a retained total binary program output. -/
def SourceInsertionImageOutcome (N H : ZFSet)
    (I0 : Order.Ideal ClassicalDegree) (rho0 : I0 ≃o I0)
    (B Z : Set ℕ) (code : RelativeCode) : Prop :=
  ∃ hN : N.IsTransitive, ∃ hZF : membershipSetStructure N ⊨ membershipZFTheory,
  ∃ hw : omega.value ∈ N,
  ∃ sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw,
    (∀ z : ZFSet, z ∈ H ↔ ∃ a : nativeIdeal hN hZF hw,
      ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (sigma a).val) = z) ∧
    ∃ hOld : I0 ≤ nativeIdeal hN hZF hw,
      (∀ a : I0, (sigma ⟨a.val,hOld a.property⟩).val = (rho0 a).val) ∧
      ∃ hB : ClassicalDegree.ofSet B ∈ nativeIdeal hN hZF hw,
        (sigma ⟨ClassicalDegree.ofSet B,hB⟩).val = ClassicalDegree.jump ⊥ ∧
        ∃ hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN hZF hw,
        ∃ X : Set ℕ, realSet X ∈ N ∧
          (∀ n, characteristic X n ∈ RelativeCode.eval
            (oracle (setJoin (TuringJump.Coding.jumpOracle 5 B) Z)) code n) ∧
          ClassicalDegree.ofSet X = (sigma ⟨ClassicalDegree.ofSet Z,hZ⟩).val

/-- Realize the source program under a generic re-presentation. Equality of the
full extensions, fixed graphs, and column values are explicit hypotheses. -/
theorem exists_inserted_program_image_of_represented_generic
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K))
      (candidateTripleGroundFunctions p0 U)
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (A : ZFSet)
      (_hGround : let Pc : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
        letI := movingConditionPreorder e Pc
        FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A)
      (j : ℕ ↪ K) (_hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (R Gamma H0 Col Bs As Js : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName j) (B : Set ℕ)
      (_hBs : Bs.val.value = realSet B)
      (_hAs : As.val.value = realSet (TuringJump.Coding.jumpOracle 5 B))
      (_hJs : Js.val.value = realSet (setJump ∅))
      (index : ℕ)
      (p : HullCondition (expandedMembershipReduct T) (conditionSet K)),
      p ≤ (⟨p0,hp0⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) →
      SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B p.val →
      Forces Set.univ programImageCode
        (programImageNames p0.val B (columnName j) Gamma.val.value index) p.val →
      ∀ F : Order.PFilter (CodedCondition (conditionSet
        (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T)))),
        movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩ ⟨⟨conditionSet K⟩,hP⟩ rfl p ∈ F →
        (∀ D ∈ transitiveModelSet e, CodedDense
            (conditionSet (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))) D → ∃ q ∈ F, q.val ∈ D) →
        ∀ (I0 : Order.Ideal ClassicalDegree) (hCount0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0),
        collapseElement e H0 = canonicalDegreeMapGraph hCount0 rho0 →
        let G : Set ZFSet := {q | q ∈ genericFilterSet
          (conditionSet (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))) F}
        let N := codedExtension (transitiveModelSet e) G
        let H := codedNameEval G (collapseElement e Gamma)
        ∀ (N0 : ZFSet) (hN0 : N0.IsTransitive)
          (hZF0 : membershipSetStructure N0 ⊨ membershipZFTheory) (hw0 : omega.value ∈ N0)
          (sigma0 : nativeIdeal hN0 hZF0 hw0 ≃o nativeIdeal hN0 hZF0 hw0),
          N = N0 →
          (∀ z : ZFSet, z ∈ H ↔ ∃ a : nativeIdeal hN0 hZF0 hw0,
            ZFSet.pair (SetDegreeObjects.degreeObject a.val)
              (SetDegreeObjects.degreeObject (sigma0 a).val) = z) →
          ∀ (word : List Bool) (Z : Set ℕ),
          codedNameEval G (collapseElement e Col) = realSet (Coding.BinaryGeneric.prependSet word Z) →
          ∃ hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN0 hZF0 hw0,
          ∃ X : Set ℕ, realSet X ∈ N0 ∧
            (∀ n, characteristic X n ∈ RelativeCode.eval
              (oracle (setJoin (TuringJump.Coding.jumpOracle 5 B) Z))
              (Coding.BinaryGeneric.prependFunctionalCode word (RelativeCode.ofNat index)) n) ∧
            ClassicalDegree.ofSet X = (sigma0 ⟨ClassicalDegree.ofSet Z,hZ⟩).val := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS hp0 A hGround j hj R Gamma H0 Col Bs As Js hCol B hBs hAs hJs
    index p hpt hFour hProgram F hpF hg I0 hCount0 rho0 hH0 N0 hN0 hZF0 hw0 sigma0 hSame hGraph0 word Z hColumn
  obtain ⟨hN,hZF,hω,C,hCval,hC,hB,hDef,sigma,hGraph,hOld,hAgree,hBase,X,hX,hOutput,hImage⟩ :=
    exists_native_realization_of_source_program K p0 extra T e hn hw hI hP hOS hp0 A hGround
      j hj R Gamma H0 Col Bs As Js hCol B hBs hAs hJs index p hpt hFour hProgram F hpF hg
      I0 hCount0 rho0 hH0
  have hCeq : C = Coding.BinaryGeneric.prependSet word Z := by
    simpa only [setTrace_realSet] using congrArg setTrace (hCval.symm.trans hColumn)
  subst C
  have hPre : realSet (Coding.BinaryGeneric.prependSet word Z) ∈ N0 := hSame ▸ hC
  have hZ : ClassicalDegree.ofSet Z ∈ nativeIdeal hN0 hZF0 hw0 :=
    ⟨Coding.BinaryGeneric.prependSet word Z,hPre,Coding.BinaryGeneric.ofSet_prependSet word Z⟩
  have hPreDegree : ClassicalDegree.ofSet (Coding.BinaryGeneric.prependSet word Z) ∈ nativeIdeal hN hZF hω :=
    ⟨_,hC,rfl⟩
  obtain ⟨hProgramUnprefixed,hImageFixed⟩ := NativeAutomorphism.prefixed_program_image_transport
    sigma0 sigma _ hGraph0 hGraph (TuringJump.Coding.jumpOracle 5 B) Z X word index
    hZ hPreDegree hOutput hImage
  exact ⟨hZ,X,hSame ▸ hX,hProgramUnprefixed,hImageFixed⟩



/-- The four source assertions determine the original map on a generic through
the initial nice condition. Only the represented generic is required to contain
the selected program condition. Presentation equalities are explicit hypotheses. -/
theorem source_insertion_image_of_nice_generic_presentation
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (RealK R Seed nu Gamma O : expandedMembershipReduct T)
      (_hR : R.val.value = realCollectionName p0 (candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (beta : Ordinal) (_hO : O.val.value = beta.toZFSet)
      {k : ℕ} (a : Fin k → Ordinal) (As : Fin k → expandedMembershipReduct T)
      (_hAs : ∀ i, (As i).val.value = (a i).toZFSet)
      (phi : CodedCohen.Formula (k+3))
      (_hGamma : Gamma.val.value = ambientCanonicalGraphName p0 beta phi
        (normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet)))
      (niceP : CodedCondition (conditionSet K)) (tau : ZFSet)
      (_hNu : nu.val.value = niceRealName (forcingCCC K) (cohenTop K) niceP tau)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (_hFresh : ∀ n, j n ∉ protectedSupport nu.val.value (⊤ : Condition K)
        ((orderEquiv K).symm niceP))
      (_hw : omega ∈ expandedMembershipReduct T)
      (H0 Col Bs Base5 Js : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName (halfColumn j false))
      (B : Set ℕ) (_hBs : Bs.val.value = realSet B)
      (_hBase5 : Base5.val.value = realSet (TuringJump.Coding.jumpOracle 5 B))
      (_hJs : Js.val.value = realSet (setJump ∅))
      (index : ℕ) (q0 : CodedCondition (conditionSet K))
      (hq : SetUniverse.mk q0.val ∈ expandedMembershipReduct T)
      (_hqp : q0 ≤ p0)
      (_hFour : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B q0)
      (_hProgram : Forces Set.univ programImageCode
        (programImageNames p0.val B (columnName (halfColumn j false)) Gamma.val.value index) q0)
      (hNice : SetUniverse.mk niceP.val ∈ expandedMembershipReduct T)
      (_hNiceTop : niceP ≤ p0)
      (_hFourNice : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B niceP)
      (Y : Set ℕ),
      let Ic : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let Pc : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
      let Top : HullCondition (expandedMembershipReduct T) (conditionSet K) := ⟨p0,hp0⟩
      let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
      letI := movingConditionPreorder e Pc
      ∀ (Old : ZFSet)
      (_hGround : FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) Old)
      (_hKR : ∀ x, x ∈ collapseElement e RealK ↔ x ∈ transitiveModelSet e ∧
        x ⊆ ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc Top)) (collapseElement e Pc))
      (_hNativeR : collapseElement e R = realCollectionName (movingConditionEquiv e Pc Top) (collapseElement e RealK))
      (_hNativeSeed : collapseElement e Seed = codedRealSeedName (L Top).val (collapseElement e R))
      (F H : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic)))),
      L (⟨niceP,hNice⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) ∈ F →
      L (⟨q0,hq⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) ∈ H →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ F, q.val ∈ D) →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ H, q.val ∈ D) →
      ∀ (I0 : Order.Ideal ClassicalDegree) (hCount0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0),
      collapseElement e H0 = canonicalDegreeMapGraph hCount0 rho0 →
      (let jc := collapsedColumnEmbedding e Ic j hj
       restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) F =
         restrictedPFilter (twoColumnComplement (halfColumn jc false) (halfColumn jc true)) H) →
      codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F} =
        codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ H} →
      (let jc := collapsedColumnEmbedding e Ic j hj
       codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Col) =
         realSet (Coding.BinaryGeneric.prependSet (chosenSourceColumnPrefix (halfColumn j false) q0)
           (CohenInsertion.insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc false) F)))) →
      SourceInsertionImageOutcome
        (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F})
        (codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma)) I0 rho0 B
        (CohenInsertion.insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal
          (halfColumn (collapsedColumnEmbedding e Ic j hj) false) F))
        (Coding.BinaryGeneric.prependFunctionalCode (chosenSourceColumnPrefix (halfColumn j false) q0)
          (RelativeCode.ofNat index)) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO k a As hAs phi hGamma
    niceP tau hNu j hj hFresh hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hqp
    hFour hProgram hNice hNiceTop hFourNice Y Old hGround hKR hNativeR hNativeSeed F H hqF hqH hgF hgH
    I0 hCount0 rho0 hH0 hRest hSame hColumn
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let Q : HullCondition S (conditionSet K) := ⟨q0,hq⟩
  let Nice : HullCondition S (conditionSet K) := ⟨niceP,hNice⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let := movingConditionPreorder e Pc
  have hQTop : Q ≤ Top := hqp
  have htF : L Top ∈ F := F.mem_of_le (L.monotone (show Nice ≤ Top from hNiceTop)) hqF
  have htH : L Top ∈ H := H.mem_of_le (L.monotone hQTop) hqH
  have hGraphEq := canonical_source_graph_value_eq_of_fresh_halfColumns K p0 extra T e hn hI hP
    hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
    Old hGround hKR hNativeR hNativeSeed F H htF htH hgF hgH hRest hSame
  obtain ⟨hN,hZF,hω,hB,hDef,sigma,hGraph,hOld,hAgree,hBase⟩ :=
    exists_native_map_of_source_four K p0 extra T e hn hw hI hP hOS hp0 Old hGround
      R Gamma H0 Bs Js B hBs hJs Nice hNiceTop hFourNice F hqF hgF I0 hCount0 rho0 hH0
  have hGraphH : ∀ z, z ∈ codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Gamma) ↔
      ∃ a : nativeIdeal hN hZF hω,
        ZFSet.pair (SetDegreeObjects.degreeObject a.val)
          (SetDegreeObjects.degreeObject (sigma a).val) = z := by
    rw [← hGraphEq]
    exact hGraph
  obtain ⟨hZ,Zout,hZout,hTotal,hFixedImage⟩ := exists_inserted_program_image_of_represented_generic
    K p0 extra T e hn hw hI hP hOS hp0 Old hGround (halfColumn j false) (fun n => hj (2*n))
    R Gamma H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index Q hQTop hFour hProgram H hqH hgH
    I0 hCount0 rho0 hH0 _ hN hZF hω sigma hSame.symm hGraphH
    (chosenSourceColumnPrefix (halfColumn j false) q0)
    (CohenInsertion.insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal
      (halfColumn (collapsedColumnEmbedding e Ic j hj) false) F)) hColumn
  exact ⟨hN,hZF,hω,sigma,hGraph,hOld,hAgree,⟨B,hB,rfl⟩,hBase,hZ,Zout,hZout,hTotal,hFixedImage⟩





/-- The initial nice condition itself lies entirely outside the two native
halves. This uses the actual source protected-support freshness, not freshness
of the stronger selected program condition. -/
theorem niceCondition_support_off_halfColumns
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (I P : S)
    (hP : P.val.value = conditionSet I.val.value)
    (nu : S) (j : ℕ ↪ I.val.value) (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)
    (nice : HullCondition S P.val.value)
    (hFresh : ∀ n, j n ∉ protectedSupport nu.val.value (⊤ : Condition I.val.value)
      ((orderEquiv I.val.value).symm (conditionEquivOfEq hP nice.val))) :
    (↑((orderEquiv (collapseElement e I)).symm
      (movingIndexedCohenConditionOrderIso e hn I P hP nice)).support : Set (collapseElement e I)) ⊆
      twoColumnComplement (halfColumn (collapsedColumnEmbedding e I j hj) false)
        (halfColumn (collapsedColumnEmbedding e I j hj) true) := by
  let source := (orderEquiv I.val.value).symm (conditionEquivOfEq hP nice.val)
  let target := (orderEquiv (collapseElement e I)).symm
    (movingIndexedCohenConditionOrderIso e hn I P hP nice)
  have hSource : (hullConditionElement nice).val.value = code source :=
    (congrArg CodedCondition.val ((orderEquiv I.val.value).apply_symm_apply
      (conditionEquivOfEq hP nice.val))).symm
  have hTarget : code target = collapseElement e (hullConditionElement nice) :=
    congrArg CodedCondition.val ((orderEquiv (collapseElement e I)).apply_symm_apply _)
  have hNative := collapsedColumnEmbedding_fresh_of_source e I j hj hn P nu
    (hullConditionElement nice) hP source hSource target hTarget hFresh
  intro i hi
  constructor
  · rintro ⟨n,rfl⟩
    exact hNative (2*n) (Or.inr hi)
  · rintro ⟨n,rfl⟩
    exact hNative (2*n+1) (Or.inr hi)


/-- Anchor F at the off-both part of the selected program condition. Source
freshness gives membership in the initial nice condition; H restores the full
program condition with the fixed source words. The presentation and program
law are derived. -/
theorem source_insertion_image_of_complement_anchor
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (RealK R Seed nu Gamma O : expandedMembershipReduct T)
      (_hR : R.val.value = realCollectionName p0 (candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (beta : Ordinal) (_hO : O.val.value = beta.toZFSet)
      {k : ℕ} (a : Fin k → Ordinal) (As : Fin k → expandedMembershipReduct T)
      (_hAs : ∀ i, (As i).val.value = (a i).toZFSet)
      (phi : CodedCohen.Formula (k+3))
      (_hGamma : Gamma.val.value = ambientCanonicalGraphName p0 beta phi
        (normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet)))
      (niceP : CodedCondition (conditionSet K)) (tau : ZFSet)
      (_hNu : nu.val.value = niceRealName (forcingCCC K) (cohenTop K) niceP tau)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (_hFresh : ∀ n, j n ∉ protectedSupport nu.val.value (⊤ : Condition K)
        ((orderEquiv K).symm niceP))
      (_hw : omega ∈ expandedMembershipReduct T)
      (H0 Col Bs Base5 Js : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName (halfColumn j false))
      (B : Set ℕ) (_hBs : Bs.val.value = realSet B)
      (_hBase5 : Base5.val.value = realSet (TuringJump.Coding.jumpOracle 5 B))
      (_hJs : Js.val.value = realSet (setJump ∅))
      (index : ℕ) (q0 : CodedCondition (conditionSet K))
      (hq : SetUniverse.mk q0.val ∈ expandedMembershipReduct T)
      (_hQNice : q0 ≤ niceP)
      (_hFour : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B q0)
      (_hProgram : Forces Set.univ programImageCode
        (programImageNames p0.val B (columnName (halfColumn j false)) Gamma.val.value index) q0)
      (_hNice : SetUniverse.mk niceP.val ∈ expandedMembershipReduct T)
      (_hNiceTop : niceP ≤ p0)
      (_hFourNice : SourceCanonicalFour (conditionSet K) p0 R.val.value Gamma.val.value H0.val.value B niceP)
      (Y : Set ℕ) (J Ys : expandedMembershipReduct T)
      (_hJ : J.val.value = columnIndexFunctionGraph j) (_hYs : Ys.val.value = realSet Y),
      let Ic : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
      let Pc : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
      let Top : HullCondition (expandedMembershipReduct T) (conditionSet K) := ⟨p0,hp0⟩
      let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
      letI := movingConditionPreorder e Pc
      ∀ (Old : ZFSet)
      (_hGround : FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) Old)
      (_hKR : ∀ x, x ∈ collapseElement e RealK ↔ x ∈ transitiveModelSet e ∧
        x ⊆ ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc Top)) (collapseElement e Pc))
      (_hNativeR : collapseElement e R = realCollectionName (movingConditionEquiv e Pc Top) (collapseElement e RealK))
      (_hNativeSeed : collapseElement e Seed = codedRealSeedName (L Top).val (collapseElement e R))
      (F : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic)))),
      (let off := twoColumnComplement (halfColumn (collapsedColumnEmbedding e Ic j hj) false)
         (halfColumn (collapsedColumnEmbedding e Ic j hj) true)
       includeRestricted off (projectCondition off
         (L (⟨q0,hq⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)))) ∈ F) →
      (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ F, q.val ∈ D) →
      ∀ (I0 : Order.Ideal ClassicalDegree) (hCount0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0),
      collapseElement e H0 = canonicalDegreeMapGraph hCount0 rho0 →
      SourceInsertionImageOutcome
        (codedExtension (transitiveModelSet e) {q | q ∈ genericFilterSet _ F})
        (codedNameEval {q | q ∈ genericFilterSet _ F} (collapseElement e Gamma)) I0 rho0 B
        (CohenInsertion.insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal
          (halfColumn (collapsedColumnEmbedding e Ic j hj) false) F))
        (Coding.BinaryGeneric.prependFunctionalCode (chosenSourceColumnPrefix (halfColumn j false) q0)
          (RelativeCode.ofNat index)) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI hP hOS hp0 RealK R Seed nu Gamma O hR hSeed beta hO k a As hAs phi hGamma
    niceP tau hNu j hj hFresh hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hQNice
    hFour hProgram hNice hNiceTop hFourNice Y J Ys hJ hYs Old hGround hKR hNativeR hNativeSeed F hqF hgF
    I0 hCount0 rho0 hH0
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Q : HullCondition S (conditionSet K) := ⟨q0,hq⟩
  let Nice : HullCondition S (conditionSet K) := ⟨niceP,hNice⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let M := transitiveModelSet e
  let jc := collapsedColumnEmbedding e Ic j hj
  let off := twoColumnComplement (halfColumn jc false) (halfColumn jc true)
  let := movingConditionPreorder e Pc
  have hNiceSupport := niceCondition_support_off_halfColumns e hn Ic Pc rfl nu j hj Nice hFresh
  have hQNiceNative : L Q ≤ L Nice := L.monotone (show Q ≤ Nice from hQNice)
  have hOffNice : includeRestricted off (projectCondition off (L Q)) ≤ L Nice :=
    IndexedCohenReservoirTransport.complement_anchor_le off (L Q) (L Nice) hQNiceNative
      (fun i hi => hNiceSupport hi)
  have hNiceF : L Nice ∈ F := F.mem_of_le hOffNice hqF
  have hqp : q0 ≤ p0 := hQNice.trans hNiceTop
  have hGroundLiteral := hGround
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hGroundLiteral
  have hGL := (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq
    _ _ (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl) M Old).mp hGroundLiteral
  have hGLCopy := hGL
  obtain ⟨_,hM,hT,_,_,hwM,_,hPM,hOM,_,_⟩ := hGLCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have hYM : realSet Y ∈ M := by
    have hY := (modelCollapse_internalReal e hn ⟨Ys,hYs.symm ▸ realSet_subset_omega Y⟩).trans hYs
    exact hY ▸ (collapseElementEquiv e Ys).property
  have hJM : columnIndexFunctionGraph jc ∈ M := by
    rw [← collapseElement_columnIndexFunctionGraph e Ic j hj hn J hJ]
    exact (collapseElementEquiv e J).property
  have h₀ := halfColumn_indexGraph_mem_zf hM hZF hwM (collapseElementEquiv e Ic).property jc hJM false
  have h₁ := halfColumn_indexGraph_mem_zf hM hZF hwM (collapseElementEquiv e Ic).property jc hJM true
  have ha := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j false)
    (fun n => hj (2*n)) Q
  have hb := chosenSourceColumnPrefix_moving_le e hn Ic Pc rfl (halfColumn j true)
    (fun n => hj (2*n+1)) Q
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at ha
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj true] at hb
  obtain ⟨H,hgH,hqH,hN,hRest,hValue,hSecond,hColValue⟩ :=
    IndexedCohenReservoirTransport.exists_indexed_reservoir_prefix_through_complement_zf (I := collapseElement e Ic) hM hZF hwM Y hYM
      (collapseElementEquiv e Ic).property hPM hOM (halfColumn jc false) (halfColumn jc true)
      (columnsDisjoint_halfColumn jc) h₀ h₁ (chosenSourceColumnPrefix (halfColumn j false) q0)
      (chosenSourceColumnPrefix (halfColumn j true) q0) F hgF (L Q) hqF ha hb
  have hLabels : {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) H} =
      CodedCondition.val '' (H : Set (CodedCondition (conditionSet (collapseElement e Ic)))) := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image]
    rfl
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
  have hColCollapse := collapseElement_columnName e hn hcheck huncheck Ic (halfColumn j false)
    (fun n => hj (2*n)) Col hCol
  rw [collapsedColumnEmbedding_halfColumn e Ic j hj false] at hColCollapse
  have hColumn : codedNameEval {q | q ∈ genericFilterSet _ H} (collapseElement e Col) =
      realSet (Coding.BinaryGeneric.prependSet (chosenSourceColumnPrefix (halfColumn j false) q0)
        (CohenInsertion.insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc false) F))) := by
    rw [hLabels,hColCollapse]
    exact hColValue
  exact source_insertion_image_of_nice_generic_presentation K p0 extra T e hn hI hP hOS hp0
    RealK R Seed nu Gamma O hR hSeed beta hO a As hAs phi hGamma niceP tau hNu j hj hFresh
    hw H0 Col Bs Base5 Js hCol B hBs hBase5 hJs index q0 hq hqp hFour hProgram hNice hNiceTop hFourNice Y
    Old hGround hKR hNativeR hNativeSeed F H hNiceF hqH hgF hgH I0 hCount0 rho0 hH0 hRest.symm hN hColumn



end TuringJump.Models.DefinabilityName.CanonicalCollapse
