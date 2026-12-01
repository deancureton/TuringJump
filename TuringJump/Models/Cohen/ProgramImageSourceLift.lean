module

public import TuringJump.Models.Cohen.ProgramImageForcing
public import TuringJump.Models.Canonical.RealNameNormalization
public import TuringJump.Models.IndexedCohen.ColumnNameSourceLift
public import TuringJump.Models.Canonical.GraphNameSourceLift

/-! Actual source forcing of the selected program assertion on the actual
source column and chosen canonical graph names, with the same original fixed
real and standard numerical index. No inverse-name substitution is used. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open CohenProgramImageForcing

/-- Native program forcing at the actual collapsed column/graph pulls back to
ambient source forcing on their exact original syntax. The real A and natural
index are unchanged; only the finite condition is moved through the order iso. -/
theorem exists_source_programImage_forcing_of_native
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (Col Gamma As : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName j) (A : Set ℕ) (_hA : As.val.value = realSet A)
      (index : ℕ),
      ∀ pNative : CodedCondition (conditionSet
        (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))),
        pNative ≤ movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩
          ⟨⟨conditionSet K⟩,hP⟩ rfl ⟨p0,hp0⟩ →
        Forces {x | x ∈ transitiveModelSet e} programImageCode
          ![codedCheck (collapseElement e (⟨⟨p0.val⟩,hp0⟩ : expandedMembershipReduct T)) omega.value,
            codedCheck (collapseElement e (⟨⟨p0.val⟩,hp0⟩ : expandedMembershipReduct T)) (realSet A),
            columnName (collapsedColumnEmbedding e ⟨⟨K⟩,hI⟩ j hj),collapseElement e Gamma,
            codedCheck (collapseElement e (⟨⟨p0.val⟩,hp0⟩ : expandedMembershipReduct T)) (finiteOrdinal index).value]
          pNative →
        ∃ p : HullCondition (expandedMembershipReduct T) (conditionSet K),
          p ≤ (⟨p0,hp0⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) ∧
          movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩ ⟨⟨conditionSet K⟩,hP⟩ rfl p = pNative ∧
          Forces Set.univ programImageCode
            ![codedCheck p0.val omega.value,codedCheck p0.val (realSet A),
              columnName j,Gamma.val.value,codedCheck p0.val (finiteOrdinal index).value] p.val := by
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS hp0 j hj Col Gamma As hCol A hA index pNative hpNative hForce
  let S := expandedMembershipReduct T
  let I : S := ⟨⟨K⟩,hI⟩
  let Ps : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let TopS := hullConditionElement Top
  let L := movingIndexedCohenConditionOrderIso e hn I Ps rfl
  let p := L.symm pNative
  have hp : p ≤ Top := by
    change pNative ≤ L Top at hpNative
    simpa only [OrderIso.symm_apply_apply] using L.symm.monotone hpNative
  have hCond : L p = pNative := L.apply_symm_apply pNative
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
  let Om : S := ⟨omega,hw⟩
  let Num : S := ⟨finiteOrdinal index,hn index⟩
  let C (x : S) : S := ⟨⟨codedCheck p0.val x.val.value⟩,hcheck TopS x⟩
  have hCheck (x : S) : collapseElement e (C x) =
      codedCheck (collapseElement e TopS) (collapseElement e x) :=
    collapseElement_check e hcheck huncheck TopS x
  have hOmega : collapseElement e Om = omega.value := collapseElement_omega e hn hw
  have hNum : collapseElement e Num = (finiteOrdinal index).value := collapseElement_numeral e hn index
  have hReal : collapseElement e As = realSet A := by
    have hSub : As.val.value ⊆ omega.value := hA.symm ▸ realSet_subset_omega A
    exact (modelCollapse_internalReal e hn ⟨As,hSub⟩).trans hA
  have hColumn := collapseElement_columnName e hn hcheck huncheck I j hj Col hCol
  let v : Fin 5 → S := ![C Om,C As,Col,Gamma,C Num]
  have hValues : (fun i => collapseElement e (v i)) =
      ![codedCheck (collapseElement e TopS) omega.value,
        codedCheck (collapseElement e TopS) (realSet A),
        columnName (collapsedColumnEmbedding e I j hj),collapseElement e Gamma,
        codedCheck (collapseElement e TopS) (finiteOrdinal index).value] := by
    funext i
    fin_cases i
    · exact (hCheck Om).trans (by rw [hOmega]; rfl)
    · exact (hCheck As).trans (by rw [hReal]; rfl)
    · exact hColumn
    · rfl
    · exact (hCheck Num).trans (by rw [hNum]; rfl)
  have hSource := (logicalForcing_nativeIndexedCohen_moving_collapse K f
    (candidateTripleGroundFunctions_pair p0 U) T e hn hI hP hOS programImageCode v p).mpr
    (by
      change Forces {x | x ∈ transitiveModelSet e} programImageCode
        (fun i => collapseElement e (v i)) (L p)
      rw [hValues,hCond]
      exact hForce)
  have hSourceValues : (fun i => (v i).val.value) =
      ![codedCheck p0.val omega.value,codedCheck p0.val (realSet A),
        columnName j,Gamma.val.value,codedCheck p0.val (finiteOrdinal index).value] := by
    funext i
    fin_cases i
    · rfl
    · exact congrArg (codedCheck p0.val) hA
    · exact hCol
    · rfl
    · rfl
  exact ⟨p,hp,hCond,hSourceValues ▸ hSource⟩

/-- The fifth-jump name is preserved by lifting from native forcing.
The source fifth-jump real is one fixed retained original parameter; there is
no assumption retaining fifth jumps of arbitrary new reals. -/
theorem exists_source_programImageNames_forcing_of_native
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet K) extra
    let f := candidateTripleGroundFunctions p0 U
    letI := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet K) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet K)) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (j : ℕ ↪ K) (hj : ∀ n, SetUniverse.mk (j n).val ∈ expandedMembershipReduct T)
      (Col Gamma As : expandedMembershipReduct T)
      (_hCol : Col.val.value = columnName j) (B : Set ℕ)
      (_hA : As.val.value = realSet (TuringJump.Coding.jumpOracle 5 B)) (index : ℕ),
      ∀ pNative : CodedCondition (conditionSet
        (collapseElement e (⟨⟨K⟩,hI⟩ : expandedMembershipReduct T))),
        pNative ≤ movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩
          ⟨⟨conditionSet K⟩,hP⟩ rfl ⟨p0,hp0⟩ →
        Forces {x | x ∈ transitiveModelSet e} programImageCode
          (programImageNames
            (collapseElement e (⟨⟨p0.val⟩,hp0⟩ : expandedMembershipReduct T)) B
            (columnName (collapsedColumnEmbedding e ⟨⟨K⟩,hI⟩ j hj)) (collapseElement e Gamma) index) pNative →
        ∃ p : HullCondition (expandedMembershipReduct T) (conditionSet K),
          p ≤ (⟨p0,hp0⟩ : HullCondition (expandedMembershipReduct T) (conditionSet K)) ∧
          movingIndexedCohenConditionOrderIso e hn ⟨⟨K⟩,hI⟩ ⟨⟨conditionSet K⟩,hP⟩ rfl p = pNative ∧
          Forces Set.univ programImageCode (programImageNames p0.val B (columnName j) Gamma.val.value index) p.val := by
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS hp0 j hj Col Gamma As hCol B hA index pNative hpNative hForce
  exact exists_source_programImage_forcing_of_native K p0 extra T e hn hw hI hP hOS hp0
    j hj Col Gamma As hCol (TuringJump.Coding.jumpOracle 5 B) hA index pNative hpNative hForce

end TuringJump.Models.DefinabilityName.CanonicalCollapse
