module

public import TuringJump.Models.SourcePrograms.SelectedSourceProgram
public import TuringJump.Models.Canonical.SourceProgramRehull
public import TuringJump.Models.SourcePrograms.SourceFourCompanionImages
public import TuringJump.Models.IndexedCohen.ElementaryColumnLookup
public import TuringJump.Models.IndexedCohen.ArithmeticFiber

/-! The actual later realization for one fixed selected source program and an
arbitrary compatible arithmetic source. The source need not belong to its
initial countable hull. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree IndexedCohen IndexedCohen.Coding
open TuringJump.Forcing TuringJump.Coding CohenInsertion ZFNativeDegreeIdeal

/-- Original ordinal syntax is explicitly listed, independent of any original
hull-retention inference from the retained graph name. -/
noncomputable def selectedSourceOrdinalObjects
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi) (n : ℕ) : ZFSet :=
  if h : n < W.arity then (W.ordinals ⟨n,h⟩).toZFSet else W.beta.toZFSet

/-- Constructed outcome only: one genuine native map, a compatible arithmetic
triple, all four same-code point laws, and its true original image of Y. -/
def SelectedSourceCompanionOutcome
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi)
    (Y : Set ℕ) (cylinder : List Bool) : Prop :=
  ∃ N : ZFSet, ∃ hN : N.IsTransitive,
  ∃ hZF : membershipSetStructure N ⊨ membershipZFTheory, ∃ hw : omega.value ∈ N,
  ∃ sigma : nativeIdeal hN hZF hw ≃o nativeIdeal hN hZF hw,
  ∃ G H : Set ℕ,
    InitialSegment cylinder (setReal (setJoin Y (setJoin G H))) ∧
    ArithmeticallyCohenGeneric (jumpOracle 5 W.B) (setJoin Y (setJoin G H)) ∧
    ArithmeticallyCohenGeneric (setJoin (jumpOracle 5 W.B) Y) (setJoin G H) ∧
    ∃ hY : ofSet Y ∈ nativeIdeal hN hZF hw,
      (sigma ⟨ofSet Y,hY⟩).val = pi (ofSet Y) ∧
    ∃ hB : ofSet W.B ∈ nativeIdeal hN hZF hw,
      (sigma ⟨ofSet W.B,hB⟩).val = jump ⊥ ∧
    ∀ Z : Set ℕ, Z = G ∨ Z = H ∨ Z = insertSet Y G ∨ Z = insertSet Y H →
      FixedNativeProgramImage N hN hZF hw sigma W.B W.code Z

/-- Actual later model realization. The source program/code is fixed first;
only arithmetic genericity and finite source compatibility are new inputs. -/
theorem exists_selectedSourceCompanionRealization
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi)
    (Y : Set ℕ) (hY : ArithmeticallyCohenGeneric (jumpOracle 5 W.B) Y)
    (cylinder : List Bool)
    (hCylinder : InitialSegment (BinaryGeneric.evenWord cylinder) (setReal Y)) :
    SelectedSourceCompanionOutcome W Y cylinder := by
  classical
  let E := halfColumnHullFunctions realColumnBase (fun _ _ _ => ∅)
  let U := realDefinitionFunctions (P := conditionSet (columnIndexSet realColumnBase)) (freshColumnGroundFunctions E)
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
    (candidateTripleGroundFunctions p0 U)
  let objects := selectedSourceOrdinalObjects W
  let fixed : Set ZFSet := {realSet W.B,realSet (jumpOracle 5 W.B),realSet (setJump ∅),
    columnIndexFunctionGraph W.wholeColumn}
  let pars := sourceProgramRehullParameters W.oldEnum Y objects fixed
  have hFixed : fixed.Countable := by simp [fixed]
  have hPars : pars.Countable := sourceProgramRehullParameters_countable W.oldEnum Y objects fixed hFixed
  obtain ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H0,
      hCountK,hRealK,hR,hSeed,hD,hH0,hOld,hRetain,hBase,hIndex,hAr,hExtra,hHull,hRest⟩ :=
    exists_canonicalCounting_freshColumn_ground p0 pi E ∅ (by simp) ZFSet.isTransitive_empty pars hPars
  let S := expandedMembershipReduct T
  have hRet : ∀ x ∈ sourceProgramRehullParameters W.oldEnum Y objects fixed, SetUniverse.mk x ∈ S := hRetain
  obtain ⟨hOldS,hObjects,hFixedRet,hYreal,hYdegree⟩ :=
    retained_of_sourceProgramRehullParameters W.oldEnum Y objects fixed hRet
  have hBeta : SetUniverse.mk W.beta.toZFSet ∈ S := by
    simpa [objects,selectedSourceOrdinalObjects] using hObjects W.arity
  have hOrdinal (i : Fin W.arity) : SetUniverse.mk (W.ordinals i).toZFSet ∈ S := by
    simpa [objects,selectedSourceOrdinalObjects,i.isLt] using hObjects i.val
  let Nu : S := ⟨W.nu.val,hOldS W.nu⟩
  let Gamma : S := ⟨W.graphName.val,hOldS W.graphName⟩
  let O : S := ⟨⟨W.beta.toZFSet⟩,hBeta⟩
  let As (i : Fin W.arity) : S := ⟨⟨(W.ordinals i).toZFSet⟩,hOrdinal i⟩
  let J : S := ⟨⟨columnIndexFunctionGraph W.wholeColumn⟩,hFixedRet _ (by simp [fixed])⟩
  let Ys : S := ⟨⟨realSet Y⟩,hYreal⟩
  let Bs : S := ⟨⟨realSet W.B⟩,hFixedRet _ (by simp [fixed])⟩
  let Base5 : S := ⟨⟨realSet (jumpOracle 5 W.B)⟩,hFixedRet _ (by simp [fixed])⟩
  let Js : S := ⟨⟨realSet (setJump ∅)⟩,hFixedRet _ (by simp [fixed])⟩
  let Col : S := ⟨⟨columnName (halfColumn W.wholeColumn false)⟩,
    hOldS ⟨⟨columnName (halfColumn W.wholeColumn false)⟩,(W.half_retention false).1⟩⟩
  have hj : ∀ n, SetUniverse.mk (W.wholeColumn n).val ∈ S :=
    elementary_columnIndexFunctionGraph_values_mem hn W.wholeColumn J rfl
  let Pc : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hPS⟩
  let Ic : S := ⟨⟨columnIndexSet realColumnBase⟩,hIndex⟩
  let Top : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨p0,hpS⟩
  let Nice : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨W.niceP.val,hOldS (hullConditionElement W.niceP)⟩
  let SourceQ : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨W.q.val,hOldS (hullConditionElement W.q)⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let jc := collapsedColumnEmbedding e Ic W.wholeColumn hj
  let off := twoColumnComplement (halfColumn jc false) (halfColumn jc true)
  let qOff := includeRestricted off (projectCondition off (L SourceQ))
  let := movingConditionPreorder e Pc
  let := collapsePreorderOfEq CountK.val.value Q.val.value hQ
  let := movingConditionPreorder e Q
  obtain ⟨hGround,hKR,hNativeR,hNativeSeed,eQ,heQ,hq,hOutcome,I0,hCount0,rho0,
      hI0,hRho0,hOldGraph,hPersistent0,hAll⟩ := hRest
  have hGroundLiteral := hGround
  rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at hGroundLiteral
  have hGL := (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq
    _ _ (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl) (transitiveModelSet e) ∅).mp hGroundLiteral
  obtain ⟨hcM,hM,hT,_,_,hwM,_,hPM,hOM,_,_⟩ := hGL
  have hMZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have hFresh := IndexedCohenReservoirTransport.complement_anchor_fresh (halfColumn jc false) (halfColumn jc true) (L SourceQ)
  have hFreshWhole : ∀ n, jc n ∉ ((orderEquiv (collapseElement e Ic)).symm qOff).support := by
    intro n hn'
    rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
    · have he : n = 2*k := by omega
      subst n
      exact hFresh.1 k (by simpa only [halfColumn,Function.Embedding.coeFn_mk,Bool.toNat_false,Nat.add_zero,Nat.two_mul,qOff,off] using hn')
    · have he : n = 2*k+1 := by omega
      subst n
      exact hFresh.2 k (by simpa only [halfColumn,Function.Embedding.coeFn_mk,Bool.toNat_true,qOff,off] using hn')
  obtain ⟨F,Whole,G,H,hqF,hgF,hWhole,hG,hH,hJoin,hStart,hTriple,hRelative⟩ :=
    exists_arithmeticTriple_model_generic (I := collapseElement e Ic) hM hcM (collapseElementEquiv e Ic).property jc
      ((orderEquiv (collapseElement e Ic)).symm qOff) hFreshWhole hY cylinder hCylinder
  have hAnchor : qOff ∈ F := by simpa only [OrderIso.apply_symm_apply] using hqF
  have hNiceMem : SetUniverse.mk W.niceP.val.val ∈ S := hOldS (hullConditionElement W.niceP)
  have hQMem : SetUniverse.mk W.q.val.val ∈ S := hOldS (hullConditionElement W.q)
  have hNu : Nu.val.value = niceRealName (forcingCCC (columnIndexSet realColumnBase))
      (cohenTop (columnIndexSet realColumnBase)) W.niceP.val W.tau.val.value := W.nu_eq
  have hFourQ : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
      R.val.value Gamma.val.value H0.val.value W.B W.q.val := by
    simpa only [hR,hH0] using W.forces_four
  have hFourNice : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
      R.val.value Gamma.val.value H0.val.value W.B W.niceP.val := by
    simpa only [hR,hH0] using W.forces_four_nice
  have hFreshSource : ∀ n, W.wholeColumn n ∉ protectedSupport Nu.val.value
      (⊤ : Condition (columnIndexSet realColumnBase)) ((orderEquiv _).symm W.niceP.val) := by
    have ht : (orderEquiv (columnIndexSet realColumnBase)).symm (cohenTop (columnIndexSet realColumnBase)) = ⊤ := by
      change (orderEquiv (columnIndexSet realColumnBase)).symm ((orderEquiv (columnIndexSet realColumnBase)) ⊤) = ⊤
      exact (orderEquiv _).symm_apply_apply ⊤
    simpa only [Nu,W.nu_eq,SelectedSourceProgram.wholeColumn,niceColumnSupport,niceColumnParameter,ht] using W.fresh_whole
  have hImages := source_four_companion_images_of_complement_anchor
    (columnIndexSet realColumnBase) p0 (freshColumnGroundFunctions E) T e hn hIndex hPS hOS hpS
    RealK R Seed Nu Gamma O hR hSeed W.beta rfl W.ordinals As (fun _ => rfl) W.formula W.graph_eq
    W.niceP.val W.tau.val.value hNu W.wholeColumn hj hFreshSource hw H0 Col Bs Base5 Js rfl
    W.B rfl rfl rfl W.index W.q.val hQMem W.program_le_nice hFourQ W.forces_program
    hNiceMem W.nice_le_top hFourNice Y J Ys rfl rfl ∅ hGround hKR hNativeR hNativeSeed
    F hAnchor hgF I0 hCount0 rho0 hOldGraph
  obtain ⟨hN,hNZF,hω,sigma,hGraph,hOldIdeal,hAgree,hB,hBase,hFourImages⟩ := hImages
  have hYI0 : ofSet Y ∈ I0 := (hI0 _).mpr hYdegree
  have hYN : ofSet Y ∈ nativeIdeal hN hNZF hω := hOldIdeal hYI0
  have hImageY : (sigma ⟨ofSet Y,hYN⟩).val = pi (ofSet Y) :=
    (hAgree ⟨ofSet Y,hYI0⟩).trans (hRho0 ⟨ofSet Y,hYI0⟩)
  have hLabels : {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) F} =
      CodedCondition.val '' (F : Set (CodedCondition (conditionSet (collapseElement e Ic)))) := by
    ext z
    simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image]
    rfl
  have hGReal : IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc false) F = G := by
    have he := IndexedCohenAdaptiveReal.eval_columnName_eq_realSet_indexedColumnReal (halfColumn jc false) F
    rw [← hLabels,hG] at he
    simpa only [setTrace_realSet] using congrArg setTrace he.symm
  have hHReal : IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc true) F = H := by
    have he := IndexedCohenAdaptiveReal.eval_columnName_eq_realSet_indexedColumnReal (halfColumn jc true) F
    rw [← hLabels,hH] at he
    simpa only [setTrace_realSet] using congrArg setTrace he.symm
  refine ⟨_,hN,hNZF,hω,sigma,G,H,hStart,hTriple,hRelative,hYN,hImageY,hB,hBase,?_⟩
  intro Z hZ
  apply hFourImages Z
  change Z = IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc false) F ∨
    Z = IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc true) F ∨
    Z = insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc false) F) ∨
    Z = insertSet Y (IndexedCohenAdaptiveReal.indexedColumnReal (halfColumn jc true) F)
  rw [hGReal,hHReal]
  exact hZ

end TuringJump.Models.DefinabilityName.CanonicalCollapse
