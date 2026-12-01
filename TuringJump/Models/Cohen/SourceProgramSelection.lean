module

public import TuringJump.Models.Canonical.NiceGraphSourceForcing
public import TuringJump.Models.Cohen.ProgramImageSourceLift

/-! Program selection for a fixed column and canonical graph. The native
construction supplies arithmetic genericity and a program index, and its
forcing statement lifts to the source syntax. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing
open CohenProgramImageForcing

/-- From the actual four source assertions, construct a program index and an
original stronger condition for the exact prechosen column and graph. The same
fixed B and original check anchor are retained. Neither arithmetic genericity,
a desired program/index nor a representative law is an additional input. -/
theorem exists_source_program_forcing_preserving_four
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (_hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (A : ZFSet)
      (_hGround : let Ps : expandedMembershipReduct T := ⟨⟨conditionSet K⟩,hP⟩
        letI := movingConditionPreorder e Ps
        FixedLogicalGroundProperties (P := collapseElement e Ps) (transitiveModelSet e) A)
      (j : ℕ ↪ K) (_hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (J Col Gamma Bs As Js : expandedMembershipReduct T)
      (_hJ : J.val.value = columnIndexFunctionGraph j)
      (_hCol : Col.val.value = columnName j)
      (B : Set ℕ) (_hBs : Bs.val.value = realSet B)
      (_hAs : As.val.value = realSet (TuringJump.Coding.jumpOracle 5 B))
      (_hJs : Js.val.value = realSet (setJump ∅))
      (R H0 : ZFSet)
      (p : HullCondition (expandedMembershipReduct T) (conditionSet K)),
      p ≤ (⟨p0,hp0⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) →
      SourceCanonicalFour (conditionSet K) p0 R Gamma.val.value H0 B p.val →
      ∃ q : HullCondition (expandedMembershipReduct T) (conditionSet K),
        q ≤ p ∧ ∃ index : ℕ,
          SourceCanonicalFour (conditionSet K) p0 R Gamma.val.value H0 B q.val ∧
          Forces Set.univ programImageCode
            (programImageNames p0.val B (columnName j) Gamma.val.value index) q.val := by
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS hp0 A hGround j hj J Col Gamma Bs As Js hJ hCol B hBs hAs hJs R H0 p hpt hFour
  let S := expandedMembershipReduct T
  let I : S := ⟨⟨K⟩,hI⟩
  let Ps : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let TopS := hullConditionElement Top
  let L := movingIndexedCohenConditionOrderIso e hn I Ps rfl
  let M := transitiveModelSet e
  let jc := collapsedColumnEmbedding e I j hj
  have hGroundLiteral : FixedLogicalGroundProperties (P := conditionSet (collapseElement e I)) M A := by
    have h := hGround
    change @FixedLogicalGroundProperties (collapseElement e Ps) (movingConditionPreorder e Ps) M A at h
    rw [movingIndexedCohenConditionPreorder_eq e hn I Ps rfl] at h
    exact (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq _ _
      (collapseElement_indexedCohenConditionSet e hn I Ps rfl) M A).mp h
  have hPropsCopy := hGroundLiteral
  obtain ⟨hc,hM,hT,_,_,hOmega,_,hPN,hON,_,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have hIN : collapseElement e I ∈ M := (collapseElementEquiv e I).property
  have hJNative : columnIndexFunctionGraph jc ∈ M := by
    rw [← collapseElement_columnIndexFunctionGraph e I j hj hn J hJ]
    exact (collapseElementEquiv e J).property
  have hGammaM : collapseElement e Gamma ∈ M := (collapseElementEquiv e Gamma).property
  have hReal (x : S) (X : Set ℕ) (hx : x.val.value = realSet X) :
      collapseElement e x = realSet X :=
    (modelCollapse_internalReal e hn ⟨x,hx.symm ▸ realSet_subset_omega X⟩).trans hx
  have hBsFix := hReal Bs B hBs
  have hJsFix := hReal Js (setJump ∅) hJs
  have hBN : realSet B ∈ M := hBsFix ▸ (collapseElementEquiv e Bs).property
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
  let Om : S := ⟨omega,hw⟩
  let C (x : S) : S := ⟨⟨codedCheck p0.val x.val.value⟩,hcheck TopS x⟩
  have hC (x : S) : collapseElement e (C x) =
      codedCheck (L Top).val (collapseElement e x) :=
    collapseElement_check e hcheck huncheck TopS x
  have hOm : collapseElement e Om = omega.value := collapseElement_omega e hn hw
  let vAuto : Fin 2 → S := ![C Om,Gamma]
  have hAutoSourceValues : (fun i => (vAuto i).val.value) =
      ![codedCheck p0.val omega.value,Gamma.val.value] := by
    funext i
    fin_cases i <;> rfl
  have hAutoSource : Forces Set.univ currentAutomorphismCode
      (fun i => (vAuto i).val.value) p.val := hAutoSourceValues.symm ▸ hFour.1
  have hAutoNative := (logicalForcing_nativeIndexedCohen_moving_collapse K f
    (candidateTripleGroundFunctions_pair p0 U) T e hn hI hP hOS currentAutomorphismCode vAuto p).mp hAutoSource
  have hAutoValues : (fun i => collapseElement e (vAuto i)) =
      ![codedCheck (L Top).val omega.value,collapseElement e Gamma] := by
    funext i
    fin_cases i
    · exact (hC Om).trans (by rw [hOm]; rfl)
    · rfl
  rw [hAutoValues] at hAutoNative
  let vEdge : Fin 4 → S := ![C Om,C Bs,C Js,Gamma]
  have hEdgeSourceValues : (fun i => (vEdge i).val.value) =
      ![codedCheck p0.val omega.value,codedCheck p0.val (realSet B),
        codedCheck p0.val (realSet (setJump ∅)),Gamma.val.value] := by
    funext i
    fin_cases i
    · rfl
    · exact congrArg (codedCheck p0.val) hBs
    · exact congrArg (codedCheck p0.val) hJs
    · rfl
  have hEdgeSource : Forces Set.univ baseEdgeCode (fun i => (vEdge i).val.value) p.val :=
    hEdgeSourceValues.symm ▸ hFour.2.2.1
  have hEdgeNative := (logicalForcing_nativeIndexedCohen_moving_collapse K f
    (candidateTripleGroundFunctions_pair p0 U) T e hn hI hP hOS baseEdgeCode vEdge p).mp hEdgeSource
  have hEdgeValues : (fun i => collapseElement e (vEdge i)) =
      ![codedCheck (L Top).val omega.value,codedCheck (L Top).val (realSet B),
        codedCheck (L Top).val (realSet (setJump ∅)),collapseElement e Gamma] := by
    funext i
    fin_cases i
    · exact (hC Om).trans (by rw [hOm]; rfl)
    · exact (hC Bs).trans (by rw [hBsFix]; rfl)
    · exact (hC Js).trans (by rw [hJsFix]; rfl)
    · rfl
  rw [hEdgeValues] at hEdgeNative
  obtain ⟨r,hrp,index,hProgram⟩ := exists_programImage_forces hc hM hZF hOmega hIN hPN hON
    jc hJNative B hBN (collapseElement e Gamma) hGammaM (L Top) (L p) (L.monotone hpt)
    hAutoNative hEdgeNative
  obtain ⟨q,_,hCondition,hProgramSource⟩ := exists_source_programImageNames_forcing_of_native
    K p0 extra T e hn hw hI hP hOS hp0 j hj Col Gamma As hCol B hAs index r
      (hrp.trans (L.monotone hpt)) hProgram
  have hqp : q ≤ p := by
    apply L.le_iff_le.mp
    rw [hCondition]
    exact hrp
  refine ⟨q,hqp,index,?_,hProgramSource⟩
  exact ⟨forces_mono _ _ _ hqp hFour.1,
    forces_mono _ _ _ hqp hFour.2.1,
    forces_mono _ _ _ hqp hFour.2.2.1,
    forces_mono _ _ _ hqp hFour.2.2.2⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
