module

public import TuringJump.Models.Cohen.SourceProgramSelection

/-! Realize the same selected source graph and program in any later suitable
canonical counting hull and ordinary native generic. Native automorphism and
whole-old agreement are constructed from the literal source forcing. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing
open CohenProgramImageForcing ZFNativeDegreeIdeal

/-- Actual later-model realization. Neither a chosen new graph value, a native
automorphism, an image representative, arithmetic genericity, nor a program law
is an input. The original source program and whole old graph remain unchanged. -/
theorem exists_native_realization_of_source_program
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
        ∃ hN : N.IsTransitive, ∃ hZF : membershipSetStructure N ⊨ membershipZFTheory,
        ∃ hω : omega.value ∈ N,
        ∃ C : Set ℕ, codedNameEval G (collapseElement e Col) = realSet C ∧
        ∃ hC : realSet C ∈ N, ∃ hB : realSet B ∈ N,
        finiteStageDefinitionCode.Realize N ![codedNameEval G (collapseElement e R),H] ∧
        ∃ sigma : nativeIdeal hN hZF hω ≃o nativeIdeal hN hZF hω,
          (∀ z : ZFSet, z ∈ H ↔ ∃ a : nativeIdeal hN hZF hω,
            ZFSet.pair (SetDegreeObjects.degreeObject a.val)
              (SetDegreeObjects.degreeObject (sigma a).val) = z) ∧
          ∃ hI0N : I0 ≤ nativeIdeal hN hZF hω,
            (∀ a : I0, (sigma ⟨a.val,hI0N a.property⟩).val = (rho0 a).val) ∧
            (sigma ⟨ClassicalDegree.ofSet B,⟨B,hB,rfl⟩⟩).val = ClassicalDegree.jump ⊥ ∧
            ∃ X : Set ℕ, realSet X ∈ N ∧
              (∀ n, characteristic X n ∈ RelativeCode.evalNat
                (oracle (setJoin (TuringJump.Coding.jumpOracle 5 B) C)) index n) ∧
              ClassicalDegree.ofSet X = (sigma ⟨ClassicalDegree.ofSet C,⟨C,hC,rfl⟩⟩).val := by
  classical
  let U := realDefinitionFunctions (P := conditionSet K) extra
  let f := candidateTripleGroundFunctions p0 U
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hw hI hP hOS hp0 A hGround j hj R Gamma H0 Col Bs As Js hCol B hBs hAs hJs
    index p hpt hFour hProgram F hpF hg I0 hCount0 rho0 hH0
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨K⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet K⟩,hP⟩
  let Top : HullCondition S (conditionSet K) := ⟨p0,hp0⟩
  let TopS := hullConditionElement Top
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  let M := transitiveModelSet e
  let G : Set ZFSet := {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) F}
  let N := codedExtension M G
  let H := codedNameEval G (collapseElement e Gamma)
  have hProps : FixedLogicalGroundProperties (P := conditionSet (collapseElement e Ic)) M A := by
    have h := hGround
    change @FixedLogicalGroundProperties (collapseElement e Pc) (movingConditionPreorder e Pc) M A at h
    rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at h
    exact (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq _ _
      (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl) M A).mp h
  obtain ⟨hc,hM,hT,_,_,hOmega,_,hPN,hON,hcheckN,_⟩ := hProps
  have hMZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have htF : L Top ∈ F := F.mem_of_le (L.monotone hpt) hpF
  have htG : (L Top).val ∈ G := (mem_genericFilterSet _ F _).mpr ⟨L Top,htF,rfl⟩
  have htM := hM _ hPN (L Top).mem
  have hMN := subset_codedExtension M G (L Top).val htG (fun x hx => (hcheckN _ htM x hx).1)
  have hN := codedExtension_transitive M G hM
  have hNZF := codedExtension_model_membershipZFTheory_zf hM hMZF hOmega hPN hON F hg
  have hωN := hMN hOmega
  have hTruth : LogicalTruth M F := (forcing_truth_of_zf_model_generic hM hMZF hOmega hPN hON F hg).2
  have hRetained (x : S) : collapseElement e x ∈ M := (collapseElementEquiv e x).property
  have hEvalRetained (x : S) : codedNameEval G (collapseElement e x) ∈ N :=
    (mem_codedExtension M G _).mpr ⟨_,hRetained x,rfl⟩
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 U T
  let Om : S := ⟨omega,hw⟩
  let Num : S := ⟨finiteOrdinal index,hn index⟩
  let Ch (x : S) : S := ⟨⟨codedCheck p0.val x.val.value⟩,hcheck TopS x⟩
  have hCheck (x : S) : codedNameEval G (collapseElement e (Ch x)) = collapseElement e x := by
    rw [show collapseElement e (Ch x) = codedCheck (L Top).val (collapseElement e x) from
      collapseElement_check e hcheck huncheck TopS x,codedNameEval_codedCheck G _ htG]
  have hReal (x : S) (X : Set ℕ) (hx : x.val.value = realSet X) : collapseElement e x = realSet X :=
    (modelCollapse_internalReal e hn ⟨x,hx.symm ▸ realSet_subset_omega X⟩).trans hx
  have hOm : codedNameEval G (collapseElement e (Ch Om)) = omega.value :=
    (hCheck Om).trans (collapseElement_omega e hn hw)
  have hBval := (hCheck Bs).trans (hReal Bs B hBs)
  have hAval := (hCheck As).trans (hReal As (TuringJump.Coding.jumpOracle 5 B) hAs)
  have hJval := (hCheck Js).trans (hReal Js (setJump ∅) hJs)
  have hNumval := (hCheck Num).trans (collapseElement_numeral e hn index)
  have hBN : realSet B ∈ N := hBval ▸ hEvalRetained (Ch Bs)
  have hAN : realSet (TuringJump.Coding.jumpOracle 5 B) ∈ N := hAval ▸ hEvalRetained (Ch As)
  have hJN : realSet (setJump ∅) ∈ N := hJval ▸ hEvalRetained (Ch Js)
  have hHN : H ∈ N := hEvalRetained Gamma
  have hColCollapse := collapseElement_columnName e hn hcheck huncheck Ic j hj Col hCol
  have htTopF : cohenTop (collapseElement e Ic) ∈ F := F.mem_of_le (le_cohenTop _ (L p)) hpF
  have htTopG : (cohenTop (collapseElement e Ic)).val ∈ G :=
    (mem_genericFilterSet _ F _).mpr ⟨_,htTopF,rfl⟩
  let C : Set ℕ := {n | ∃ q : Condition (collapseElement e Ic), code q ∈ G ∧
    q.Mem (collapsedColumnEmbedding e Ic j hj n) true}
  have hCval : codedNameEval G (collapseElement e Col) = realSet C := by
    rw [hColCollapse]
    exact eval_columnName _ G htTopG
  have hCN : realSet C ∈ N := hCval ▸ hEvalRetained Col
  have hSound (n : ℕ) (phi : CodedCohen.Formula n) (v : Fin n → S)
      (hForce : Forces Set.univ phi (fun i => (v i).val.value) p.val) :
      phi.Realize N (fun i => codedNameEval G (collapseElement e (v i))) := by
    have hNative := (logicalForcing_nativeIndexedCohen_moving_collapse K f
      (candidateTripleGroundFunctions_pair p0 U) T e hn hI hP hOS phi v p).mp hForce
    exact (hTruth phi (fun i => collapseElement e (v i)) (fun i => hRetained (v i))).mp ⟨L p,hpF,hNative⟩
  have hAutoForce : Forces Set.univ currentAutomorphismCode
      (fun i => ((![Ch Om,Gamma] : Fin 2 → S) i).val.value) p.val := by
    have he : (fun i => ((![Ch Om,Gamma] : Fin 2 → S) i).val.value) =
        ![codedCheck p0.val omega.value,Gamma.val.value] := by funext i; fin_cases i <;> rfl
    exact he.symm ▸ hFour.1
  have hAuto := hSound 2 currentAutomorphismCode ![Ch Om,Gamma] hAutoForce
  have hAutoVal : (fun i => codedNameEval G (collapseElement e ((![Ch Om,Gamma] : Fin 2 → S) i))) =
      ![omega.value,H] := by funext i; fin_cases i; exact hOm; rfl
  rw [hAutoVal] at hAuto
  let autoValues : Fin 2 → membershipSetStructure N := ![⟨omega,hωN⟩,⟨⟨H⟩,hHN⟩]
  have hAutoTyped : currentAutomorphismCode.Realize N (fun i => (autoValues i).val.value) := by
    have he : (fun i => (autoValues i).val.value) = ![omega.value,H] := by funext i; fin_cases i <;> rfl
    rw [he]
    exact hAuto
  have hAutoLiteral := (currentAutomorphismCode_realize N autoValues).mp hAutoTyped
  obtain ⟨sigma,hGraph⟩ := (NativeAutomorphism.currentAutomorphismFormula_iff_native hN hNZF hωN
    (0 : Fin 2) 1 autoValues rfl).mp hAutoLiteral
  have hDefinitionForce : Forces Set.univ finiteStageDefinitionCode
      (fun i => ((![R,Gamma] : Fin 2 → S) i).val.value) p.val := by
    have he : (fun i => ((![R,Gamma] : Fin 2 → S) i).val.value) = ![R.val.value,Gamma.val.value] := by
      funext i; fin_cases i <;> rfl
    exact he.symm ▸ hFour.2.1
  have hDefinition := hSound 2 finiteStageDefinitionCode ![R,Gamma] hDefinitionForce
  have hDefinitionVal : (fun i => codedNameEval G (collapseElement e ((![R,Gamma] : Fin 2 → S) i))) =
      ![codedNameEval G (collapseElement e R),H] := by funext i; fin_cases i <;> rfl
  rw [hDefinitionVal] at hDefinition
  have hOldForce : Forces Set.univ graphSubsetCode
      (fun i => ((![Ch H0,Gamma] : Fin 2 → S) i).val.value) p.val := by
    have he : (fun i => ((![Ch H0,Gamma] : Fin 2 → S) i).val.value) =
        ![codedCheck p0.val H0.val.value,Gamma.val.value] := by funext i; fin_cases i <;> rfl
    exact he.symm ▸ hFour.2.2.2
  have hOld := hSound 2 graphSubsetCode ![Ch H0,Gamma] hOldForce
  have hOldVal : (fun i => codedNameEval G (collapseElement e ((![Ch H0,Gamma] : Fin 2 → S) i))) =
      ![canonicalDegreeMapGraph hCount0 rho0,H] := by
    funext i
    fin_cases i
    · exact (hCheck H0).trans hH0
    · rfl
  rw [hOldVal,graphSubsetCode,CodedCohen.realize_boundedAll] at hOld
  have hOldM : canonicalDegreeMapGraph hCount0 rho0 ∈ M := hH0 ▸ hRetained H0
  have hOldN := hMN hOldM
  have hI0N := le_nativeIdeal_of_canonicalGraph_mem hN hNZF hωN hCount0 rho0 hOldN
  have hAgree (a : I0) : (sigma ⟨a.val,hI0N a.property⟩).val = (rho0 a).val := by
    have hpOld := (mem_canonicalDegreeMapGraph hCount0 rho0 _).mpr ⟨a,rfl⟩
    have hpH : ZFSet.pair (SetDegreeObjects.degreeObject a.val)
        (SetDegreeObjects.degreeObject (rho0 a).val) ∈ H :=
      hOld _ (hN _ hOldN hpOld) hpOld
    obtain ⟨b,hb⟩ := (hGraph _).mp hpH
    obtain ⟨h0,h1⟩ := ZFSet.pair_inj.mp hb
    have hb' : b = ⟨a.val,hI0N a.property⟩ := Subtype.ext (SetDegreeObjects.degreeObject_injective h0)
    rw [hb'] at h1
    exact SetDegreeObjects.degreeObject_injective h1
  have hEdgeForce : Forces Set.univ baseEdgeCode
      (fun i => ((![Ch Om,Ch Bs,Ch Js,Gamma] : Fin 4 → S) i).val.value) p.val := by
    have he : (fun i => ((![Ch Om,Ch Bs,Ch Js,Gamma] : Fin 4 → S) i).val.value) =
        ![codedCheck p0.val omega.value,codedCheck p0.val (realSet B),codedCheck p0.val (realSet (setJump ∅)),Gamma.val.value] := by
      funext i
      fin_cases i
      · rfl
      · exact congrArg (codedCheck p0.val) hBs
      · exact congrArg (codedCheck p0.val) hJs
      · rfl
    exact he.symm ▸ hFour.2.2.1
  have hEdge := hSound 4 baseEdgeCode ![Ch Om,Ch Bs,Ch Js,Gamma] hEdgeForce
  have hEdgeVal : (fun i => codedNameEval G (collapseElement e ((![Ch Om,Ch Bs,Ch Js,Gamma] : Fin 4 → S) i))) =
      ![omega.value,realSet B,realSet (setJump ∅),H] := by
    funext i
    fin_cases i
    · exact hOm
    · exact hBval
    · exact hJval
    · rfl
  rw [hEdgeVal] at hEdge
  let edgeValues : Fin 4 → membershipSetStructure N :=
    ![⟨omega,hωN⟩,⟨⟨realSet B⟩,hBN⟩,⟨⟨realSet (setJump ∅)⟩,hJN⟩,⟨⟨H⟩,hHN⟩]
  have hEdgeTyped : baseEdgeCode.Realize N (fun i => (edgeValues i).val.value) := by
    have he : (fun i => (edgeValues i).val.value) = ![omega.value,realSet B,realSet (setJump ∅),H] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact hEdge
  have hPair := (ProgramImage.fullDegreeEdgeFormula_iff hN hNZF hωN (0 : Fin 4) 1 2 3 edgeValues rfl).mp
    ((baseEdgeCode_realize N edgeValues).mp hEdgeTyped)
  simp only [edgeValues,Matrix.cons_val,setTrace_realSet] at hPair
  obtain ⟨b,hbEdge⟩ := (hGraph _).mp hPair
  obtain ⟨hbB,hbJ⟩ := ZFSet.pair_inj.mp hbEdge
  have hbBase : b = ⟨ClassicalDegree.ofSet B,⟨B,hBN,rfl⟩⟩ :=
    Subtype.ext (SetDegreeObjects.degreeObject_injective hbB)
  have hBaseImage : (sigma ⟨ClassicalDegree.ofSet B,⟨B,hBN,rfl⟩⟩).val = ClassicalDegree.jump ⊥ := by
    rw [← hbBase]
    exact SetDegreeObjects.degreeObject_injective hbJ
  have hProgramForce : Forces Set.univ programImageCode
      (fun i => ((![Ch Om,Ch As,Col,Gamma,Ch Num] : Fin 5 → S) i).val.value) p.val := by
    have he : (fun i => ((![Ch Om,Ch As,Col,Gamma,Ch Num] : Fin 5 → S) i).val.value) =
        programImageNames p0.val B (columnName j) Gamma.val.value index := by
      funext i
      fin_cases i
      · rfl
      · exact congrArg (codedCheck p0.val) hAs
      · exact hCol
      · rfl
      · rfl
    exact he.symm ▸ hProgram
  have hProgramValue := hSound 5 programImageCode ![Ch Om,Ch As,Col,Gamma,Ch Num] hProgramForce
  have hProgramVal : (fun i => codedNameEval G (collapseElement e ((![Ch Om,Ch As,Col,Gamma,Ch Num] : Fin 5 → S) i))) =
      ![omega.value,realSet (TuringJump.Coding.jumpOracle 5 B),realSet C,H,(finiteOrdinal index).value] := by
    funext i
    fin_cases i
    · exact hOm
    · exact hAval
    · exact hCval
    · rfl
    · exact hNumval
  rw [hProgramVal] at hProgramValue
  let programValues : Fin 5 → membershipSetStructure N :=
    ![⟨omega,hωN⟩,⟨⟨realSet (TuringJump.Coding.jumpOracle 5 B)⟩,hAN⟩,
      ⟨⟨realSet C⟩,hCN⟩,⟨⟨H⟩,hHN⟩,ZFPrimitiveOracleGraphs.number hN hωN index]
  have hProgramTyped : programImageCode.Realize N (fun i => (programValues i).val.value) := by
    have he : (fun i => (programValues i).val.value) =
        ![omega.value,realSet (TuringJump.Coding.jumpOracle 5 B),realSet C,H,(finiteOrdinal index).value] := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact hProgramValue
  obtain ⟨X,hOutput,hImage⟩ := (ProgramImage.programImageFormula_iff_nativeImage hN hNZF
    (0 : Fin 5) 1 2 3 4 programValues rfl (TuringJump.Coding.jumpOracle 5 B) C rfl rfl index rfl sigma hGraph).mp
      ((programImageCode_realize N programValues).mp hProgramTyped)
  have hXN := ProgramImage.output_realSet_mem hN hNZF hωN (TuringJump.Coding.jumpOracle 5 B) C X hAN hCN index hOutput
  exact ⟨hN,hNZF,hωN,C,hCval,hCN,hBN,hDefinition,sigma,hGraph,hI0N,hAgree,hBaseImage,X,hXN,hOutput,hImage⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
