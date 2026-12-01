module

public import TuringJump.Models.Cohen.SourceProgramSelection
public import TuringJump.Models.IndexedCohen.HalfColumnSourceLift

/-! Actual canonical fresh ground and designated-half program selection from an
arbitrary original degree automorphism. No generic model, persistent current
map, canonical name, or program is an input to the final construction. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree IndexedCohen IndexedCohen.Coding
open CohenProgramImageForcing

private theorem exists_first_indexed_generic_of_triple
    (M I P Q : ZFSet) [Preorder (CodedCondition Q)]
    (hEq : P = conditionSet I) (hM : M.IsTransitive)
    (hT : membershipSetStructure M ⊨ membershipTheory) (hQ : Q ∈ M)
    (p : CodedCondition P) (q : CodedCondition Q) (Outcome : Set ZFSet → Prop) :
    letI := indexedCohenPreorderOfEq I P hEq
    (∃ F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)),
      productCondition (productCondition p q) q ∈ F ∧
      ∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D → ∃ r ∈ F, r.val ∈ D) →
    (∀ F : Order.PFilter (CodedCondition (ZFSet.prod (ZFSet.prod P Q) Q)),
      productCondition (productCondition p q) q ∈ F →
      (∀ D ∈ M, CodedDense (ZFSet.prod (ZFSet.prod P Q) Q) D → ∃ r ∈ F, r.val ∈ D) →
      Outcome {r | r ∈ genericFilterSet P (leftFilter (leftFilter F))}) →
    ∃ F : Order.PFilter (CodedCondition (conditionSet I)),
      conditionEquivOfEq hEq p ∈ F ∧
      (∀ D ∈ M, CodedDense (conditionSet I) D → ∃ r ∈ F, r.val ∈ D) ∧
      Outcome {r | r ∈ genericFilterSet (conditionSet I) F} := by
  subst P
  intro hExists hAll
  obtain ⟨F,hF,hg⟩ := hExists
  have hgPair := leftFilter_model_generic hM hT hQ F hg
  have hgFirst := leftFilter_model_generic hM hT hQ (leftFilter F) hgPair
  exact ⟨leftFilter (leftFilter F),⟨q,⟨q,hF⟩⟩,hgFirst,hAll F hF hg⟩

/-- Output data only: the theorem below actually constructs this source hull,
nice parameter, fresh whole column, retained designated/reservoir halves and
selected program, from the original automorphism and old context. -/
def CanonicalSourceProgramData
    (S : membershipLanguage.ElementarySubstructure SetUniverse)
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))) (pi : ClassicalDegree ≃o ClassicalDegree) (B : Set ℕ) : Prop :=
  letI := realColumnBase_uncountable
  ∃ niceP : HullCondition S (conditionSet (columnIndexSet realColumnBase)), niceP.val ≤ p0 ∧
    ∃ tau nu : S, nu.val.value = niceColumnParameter realColumnBase niceP.val tau.val.value ∧
      ForcesEq niceP.val tau.val.value nu.val.value ∧
      (niceColumnSupport realColumnBase niceP.val tau.val.value).Countable ∧
      let alpha := niceFreshColumn realColumnBase niceP.val tau.val.value
      let j := columnEmbedding realColumnBase alpha
      (∀ n, j n ∉ niceColumnSupport realColumnBase niceP.val tau.val.value) ∧
      (∀ (b : Bool) (n : ℕ), halfColumn j b n ∉ niceColumnSupport realColumnBase niceP.val tau.val.value) ∧
      (∀ b : Bool, SetUniverse.mk (columnName (halfColumn j b)) ∈ S ∧
        SetUniverse.mk (columnIndexFunctionGraph (halfColumn j b)) ∈ S) ∧
      ∃ beta : Ordinal, ∃ k : ℕ, ∃ a : Fin k → Ordinal,
      ∃ phi : CodedCohen.Formula (k+3), ∃ Gamma : S,
        Gamma.val.value = ambientCanonicalGraphName p0 beta phi
          (normalizedCanonicalParameters p0 nu.val.value (fun i => (a i).toZFSet)) ∧
        ∃ q : HullCondition S (conditionSet (columnIndexSet realColumnBase)), q ≤ niceP ∧ ∃ index : ℕ,
          SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0 (realCollectionName p0 (candidateRealNames p0))
            Gamma.val.value (GlobalDegreeExtension.globalGraph pi) B q.val ∧
          Forces Set.univ programImageCode
            (programImageNames p0.val B (columnName (halfColumn j false)) Gamma.val.value index) q.val ∧
          SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
            (realCollectionName p0 (candidateRealNames p0)) Gamma.val.value
            (GlobalDegreeExtension.globalGraph pi) B niceP.val

/-- Actual upper construction with one fixed original inverse base B. The
following corollary chooses B from the arbitrary original pi before the hull
and every generic. All model/map/name/program obligations are constructed. -/
theorem exists_canonical_source_program_ground_of_inverse_base
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))) (pi : ClassicalDegree ≃o ClassicalDegree)
    (B : Set ℕ) (hPiB : pi (ofSet B) = jump ⊥)
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    let U := realDefinitionFunctions (P := (conditionSet (columnIndexSet realColumnBase)))
      (freshColumnGroundFunctions (halfColumnHullFunctions realColumnBase extra))
    letI := membershipExpansionStructure (logicalClausePredicates (P := (conditionSet (columnIndexSet realColumnBase))))
      (candidateTripleGroundFunctions p0 U)
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ _e : ℕ ≃ expandedMembershipReduct T,
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ n (a b : expandedMembershipReduct T), SetUniverse.mk
        (extra n a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      CanonicalSourceProgramData (expandedMembershipReduct T) p0 pi B := by
  classical
  let E := halfColumnHullFunctions realColumnBase extra
  let V := freshColumnGroundFunctions E
  let U := realDefinitionFunctions (P := (conditionSet (columnIndexSet realColumnBase))) V
  let := membershipExpansionStructure (logicalClausePredicates (P := (conditionSet (columnIndexSet realColumnBase))))
    (candidateTripleGroundFunctions p0 U)
  let := realColumnBase_uncountable
  let pars := insert (realSet B) (insert (realSet (TuringJump.Coding.jumpOracle 5 B))
    (insert (realSet (setJump ∅)) (insert (SetDegreeObjects.degreeObject (ofSet B))
      (insert (SetDegreeObjects.degreeObject (jump ⊥)) params))))
  have hparsc : pars.Countable := ((((hp.insert _).insert _).insert _).insert _).insert _
  obtain ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H,
      hCountK,hRealK,hR,hSeed,hD,hH,hOld,hRetain,hBase,hIndex,hAr,hExtra,hHull,hRest⟩ :=
    exists_canonicalCounting_freshColumn_ground p0 pi E A hAc hAt pars hparsc
  let S := expandedMembershipReduct T
  let Pc : S := ⟨⟨(conditionSet (columnIndexSet realColumnBase))⟩,hPS⟩
  let Ic : S := ⟨⟨(columnIndexSet realColumnBase)⟩,hIndex⟩
  let Top : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨p0,hpS⟩
  let := movingConditionPreorder e Pc
  let := collapsePreorderOfEq CountK.val.value Q.val.value hQ
  let := movingConditionPreorder e Q
  let pn := movingConditionEquiv e Pc Top
  let qn := movingConditionEquiv e Q (hullCollapseEmptyCondition hn CountK Q hQ)
  obtain ⟨hGround,hCandidates,hRc,hSeedc,eQ,heQ,hq,hOutcome,I0,hCount0,rho0,
      hI0,hRho0,hHc,hPersistent0,hAll⟩ := hRest
  have hBI0 : ofSet B ∈ I0 := (hI0 _).mpr (hRetain _ (by simp [pars]))
  have hzI0 : jump ⊥ ∈ I0 := (hI0 _).mpr (hRetain _ (by simp [pars]))
  let Bs : S := ⟨⟨realSet B⟩,hRetain _ (by simp [pars])⟩
  let As : S := ⟨⟨realSet (TuringJump.Coding.jumpOracle 5 B)⟩,hRetain _ (by simp [pars])⟩
  let Js : S := ⟨⟨realSet (setJump ∅)⟩,hRetain _ (by simp [pars])⟩
  have hPropsCopy := hGround
  obtain ⟨hcM,hMt,hMT,_,_,hOmega,_,hPN,_,_,_⟩ := hPropsCopy
  have hQM : collapseElement e Q ∈ transitiveModelSet e := (collapseElementEquiv e Q).property
  have hEq : collapseElement e Pc = conditionSet (collapseElement e Ic) :=
    collapseElement_indexedCohenConditionSet e hn Ic Pc rfl
  have hExists := hOutcome.2.1
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hExists
  have hAllIndexed := hAll
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hAllIndexed
  let Outcome (G : Set ZFSet) : Prop :=
    @CanonicalFirstNameSemantics (collapseElement e Pc)
      (indexedCohenPreorderOfEq (collapseElement e Ic) (collapseElement e Pc) hEq)
      (transitiveModelSet e) G pn (collapseElement e R) (collapseElement e Seed) ∧
    PersistentWholeNativePiExtensionAt (codedExtension (transitiveModelSet e) G) I0 pi
  obtain ⟨F,htF,hg,hFirst⟩ := exists_first_indexed_generic_of_triple
    (transitiveModelSet e) (collapseElement e Ic) (collapseElement e Pc) (collapseElement e Q)
    hEq hMt hMT hQM pn qn Outcome hExists hAllIndexed
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let G : Set ZFSet := {r | r ∈ genericFilterSet (conditionSet (collapseElement e Ic)) F}
  have htF' : L Top ∈ F := htF
  have hSem : CanonicalFirstNameSemantics (transitiveModelSet e) G (L Top)
      (collapseElement e R) (collapseElement e Seed) :=
    (IndexedCohen.SemanticTransport.canonicalFirstNameSemantics_of_conditionSet_eq _ _ hEq
      (transitiveModelSet e) G pn (collapseElement e R) (collapseElement e Seed)).mp hFirst.1
  obtain ⟨I,hCover,hCount,hJumpClosed,hI0I,sigma,hPersistent,hGraph,hAgreePi⟩ := hFirst.2
  have hBI : ofSet B ∈ I := hI0I hBI0
  have hImage : (sigma ⟨ofSet B,hBI⟩).val = jump ⊥ := (hAgreePi ⟨ofSet B,hBI0⟩).trans hPiB
  have hExt : ∀ a : I0, (sigma ⟨a.val,hI0I a.property⟩).val = (rho0 a).val :=
    fun a => (hAgreePi a).trans (hRho0 a).symm
  obtain ⟨niceP,hNiceTop,hNiceF,tau,hNu,hj,hSourceEq,hSourceCount,hSourceFresh,
      hShape,hJGraph,hJName,hNativeFresh,beta,k,a,phi,Gamma,hGamma,hGammaValue,hFour⟩ :=
    exists_nice_canonical_source_forcing p0 V T e hn hw hIndex hPS hOS hpS hHull A hGround
      R Seed H Bs Js hR hSeed B rfl rfl F htF' hg hSem I hCount sigma hCover hPersistent
      (hI0I hzI0) hBI hImage I0 hCount0 rho0 hI0I hExt hHc
  let nu : S := ⟨⟨niceColumnParameter realColumnBase niceP.val tau.val.value⟩,hNu⟩
  let alpha := niceFreshColumn realColumnBase niceP.val tau.val.value
  let j := columnEmbedding realColumnBase alpha
  have hAlpha : SetUniverse.mk alpha.val ∈ S := by
    have h := hj 0
    change SetUniverse.mk (ZFSet.pair alpha.val (finiteOrdinal 0).value) ∈ S at h
    exact (elementary_pair_components_mem S alpha.val (finiteOrdinal 0).value h).1
  obtain ⟨hNames,hGraphs⟩ := halfColumn_operator_closures_of_extra realColumnBase extra hExtra
  obtain ⟨j0,hj0,hj0eq,Col0,J0,hCol0,hJ0,hCol0c,hJ0c,hCol0M,hJ0M⟩ :=
    exists_halfColumn_source_names_of_operator_closure e hn
      (canonicalCounting_check_closure p0 U T).1 (canonicalCounting_check_closure p0 U T).2
      realColumnBase hNames hGraphs hIndex alpha hAlpha hj false
  obtain ⟨q,hqNice,index,hFourQ,hProgram⟩ := exists_source_program_forcing_preserving_four
    (columnIndexSet realColumnBase) p0 V T e hn hw hIndex hPS hOS hpS A hGround j0 hj0 J0 Col0 Gamma Bs As Js
      hJ0 hCol0 B rfl rfl rfl R.val.value H.val.value niceP hNiceTop hFour
  have hHalf (b : Bool) : SetUniverse.mk (columnName (halfColumn j b)) ∈ S ∧
      SetUniverse.mk (columnIndexFunctionGraph (halfColumn j b)) ∈ S :=
    ⟨halfColumn_names_mem_of_operator_closure realColumnBase hNames alpha hAlpha b,
      halfColumn_graphs_mem_of_operator_closure realColumnBase hGraphs alpha hAlpha b⟩
  refine ⟨T,e,hOld,?_,?_,?_⟩
  · intro x hx
    exact hRetain x (by simp only [pars,Set.mem_insert_iff]; tauto)
  · intro n x y
    exact hExtra (n+4) x y
  · refine ⟨niceP,hNiceTop,tau,nu,rfl,hSourceEq,hSourceCount,hSourceFresh,?_,hHalf,
      beta,k,a,phi,Gamma,hGamma,q,hqNice,index,?_,?_,?_⟩
    · exact fun b => halfColumn_fresh j hSourceFresh b
    · simpa only [hR,hH] using hFourQ
    · simpa only [hj0eq] using hProgram
    · simpa only [hR,hH] using hFour

/-- An arbitrary original pi has an actual inverse-base representative B,
chosen before the canonical hull and every generic/program choice. -/
theorem exists_canonical_source_program_ground
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))) (pi : ClassicalDegree ≃o ClassicalDegree)
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    let U := realDefinitionFunctions (P := (conditionSet (columnIndexSet realColumnBase)))
      (freshColumnGroundFunctions (halfColumnHullFunctions realColumnBase extra))
    letI := membershipExpansionStructure (logicalClausePredicates (P := (conditionSet (columnIndexSet realColumnBase))))
      (candidateTripleGroundFunctions p0 U)
    ∃ B : Set ℕ, ofSet B = pi.symm (jump ⊥) ∧
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ _e : ℕ ≃ expandedMembershipReduct T,
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ n (a b : expandedMembershipReduct T), SetUniverse.mk
        (extra n a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      CanonicalSourceProgramData (expandedMembershipReduct T) p0 pi B := by
  obtain ⟨B,hB⟩ := Quotient.exists_rep (pi.symm (jump ⊥))
  change ofSet B = pi.symm (jump ⊥) at hB
  have hPiB : pi (ofSet B) = jump ⊥ := by rw [hB,pi.apply_symm_apply]
  exact ⟨B,hB,exists_canonical_source_program_ground_of_inverse_base
    p0 pi B hPiB extra A hAc hAt params hp⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
