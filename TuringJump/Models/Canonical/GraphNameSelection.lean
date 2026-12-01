module

public import TuringJump.Models.Persistent.GraphBaseEdgeForcing
public import TuringJump.Models.Persistent.GraphExtensionForcing

/-! Select an actual normalized canonical graph name before forcing the three
source assertions. The graph name, map and whole-real collection remain the same. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.Canonical.GraphNameSelection
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree
open DefinabilityName DefinabilityName.CanonicalCollapse
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Every retained name evaluating to the same actual persistent graph admits
one original stronger condition forcing all three assertions. Actual finite
formula existence and the old first-jump real are constructed inside the proof. -/
theorem exists_forces_all_of_canonical_graph_value {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (t : CodedCondition P) (ht : t ∈ F) (R Seed : ZFSet) (hRM : R ∈ M)
    (hSem : CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet P F} t R Seed)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ,
      realSet X ∈ codedExtension M {q | q ∈ genericFilterSet P F} ∧ ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : Persistent rho) (hz : jump ⊥ ∈ I)
    (B : Set ℕ) (hBM : realSet B ∈ M) (hBI : ofSet B ∈ I)
    (hImage : (rho ⟨ofSet B,hBI⟩).val = jump ⊥)
    (Gamma : ZFSet) (hGamma : Gamma ∈ M)
    (hValue : codedNameEval {q | q ∈ genericFilterSet P F} Gamma = canonicalDegreeMapGraph hI rho) :
    realSet (setJump ∅) ∈ M ∧ ∃ p ∈ F, p ≤ t ∧
      Forces {x | x ∈ M} currentAutomorphismCode ![codedCheck t.val omega.value,Gamma] p ∧
      Forces {x | x ∈ M} finiteStageDefinitionCode ![R,Gamma] p ∧
      Forces {x | x ∈ M} baseEdgeCode
        ![codedCheck t.val omega.value,codedCheck t.val (realSet B),
          codedCheck t.val (realSet (setJump ∅)),Gamma] p := by
  have hPropsCopy := hProps
  obtain ⟨hc,hM,hT,_,_,hω,_,hP,hO,hcheck,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  let N := codedExtension M G
  have htM := hM _ hP t.mem
  have htG : t.val ∈ G := (mem_genericFilterSet P F _).mpr ⟨t,ht,rfl⟩
  have hMN := subset_codedExtension M G t.val htG (fun x hx => (hcheck _ htM x hx).1)
  have hNZF := codedExtension_model_membershipZFTheory_zf hM hZF hω hP hO F hg
  have hωN := hMN hω
  have hN := codedExtension_transitive M G hM
  have hNc := codedExtension_countable M G hc
  have hGraph : canonicalDegreeMapGraph hI rho ∈ N :=
    (mem_codedExtension M G _).mpr ⟨Gamma,hGamma,hValue⟩
  have hRN : extensionRealObjects M G ∈ N := hSem.2.2.1
  have hR : ∀ x ∈ N, x ∈ extensionRealObjects M G ↔ x ⊆ omega.value := by
    intro x hx
    change x ∈ codedExtension M G at hx
    simp only [extensionRealObjects,ZFSet.mem_sep,and_iff_right hx]
  obtain ⟨hGraph',hDef⟩ :=
    PersistentGraphFiniteStage.canonicalGraph_realize_finiteStageDefinitionFormula_of_exact_real_cover
      hNc hN hNZF hωN hRN hR hCover hI rho hp hz
  let defValues : Fin 2 → membershipSetStructure N :=
    ![⟨⟨extensionRealObjects M G⟩,hRN⟩,⟨⟨canonicalDegreeMapGraph hI rho⟩,hGraph'⟩]
  have hDefCode := (finiteStageDefinitionCode_realize N defValues).mpr hDef
  have hDefEval : (fun i => (defValues i).val.value) =
      (fun i => codedNameEval G (![R,Gamma] i)) := by
    funext i
    fin_cases i
    · exact hSem.1.symm
    · exact hValue.symm
  rw [hDefEval] at hDefCode
  have hDefNames (i : Fin 2) : (![R,Gamma] i) ∈ M := by
    fin_cases i <;> assumption
  let autoValues : Fin 2 → membershipSetStructure N :=
    ![⟨omega,hωN⟩,⟨⟨canonicalDegreeMapGraph hI rho⟩,hGraph⟩]
  have hAuto := NativeAutomorphism.currentAutomorphismFormula_of_canonicalGraph
    hN hNZF hωN hI rho hCover hGraph
  have hAutoCode := (currentAutomorphismCode_realize N autoValues).mpr hAuto
  have hAutoEval : (fun i => (autoValues i).val.value) =
      (fun i => codedNameEval G (![codedCheck t.val omega.value,Gamma] i)) := by
    funext i
    fin_cases i
    · exact (codedNameEval_codedCheck G t.val htG _).symm
    · exact hValue.symm
  rw [hAutoEval] at hAutoCode
  have hAutoNames (i : Fin 2) : (![codedCheck t.val omega.value,Gamma] i) ∈ M := by
    fin_cases i
    · exact (hcheck _ htM _ hω).1
    · exact hGamma
  have hEmpty : realSet (∅ : Set ℕ) ∈ M := by
    have he : realSet (∅ : Set ℕ) = (finiteOrdinal 0).value := by
      ext z
      simp [realSet,finiteOrdinal_zero_value]
    rw [he]
    exact hM _ hω (finiteOrdinal_mem_omega 0)
  have hJ0 := ZFOracleComputabilityClosure.jump_realSet_mem hM hZF hω ∅ hEmpty
  have hEdge : ZFSet.pair (SetDegreeObjects.degreeClass B)
      (SetDegreeObjects.degreeClass (setJump ∅)) ∈ canonicalDegreeMapGraph hI rho := by
    apply (mem_canonicalDegreeMapGraph hI rho _).mpr
    refine ⟨⟨ofSet B,hBI⟩,?_⟩
    change ZFSet.pair (SetDegreeObjects.degreeObject (ofSet B))
      (SetDegreeObjects.degreeObject (rho ⟨ofSet B,hBI⟩).val) = _
    rw [hImage]
    rfl
  let edgeValues : Fin 4 → membershipSetStructure N :=
    ![⟨omega,hωN⟩,⟨⟨realSet B⟩,hMN hBM⟩,⟨⟨realSet (setJump ∅)⟩,hMN hJ0⟩,
      ⟨⟨canonicalDegreeMapGraph hI rho⟩,hGraph⟩]
  have hEdgeFormula := (ProgramImage.fullDegreeEdgeFormula_iff hN hNZF hωN
    (0 : Fin 4) 1 2 3 edgeValues rfl).mpr
      (by simpa only [edgeValues,Matrix.cons_val,Fin.reduceFinMk,setTrace_realSet] using hEdge)
  have hEdgeCode := (baseEdgeCode_realize N edgeValues).mpr hEdgeFormula
  let edgeNames : Fin 4 → ZFSet :=
    ![codedCheck t.val omega.value,codedCheck t.val (realSet B),codedCheck t.val (realSet (setJump ∅)),Gamma]
  have hEdgeEval : (fun i => (edgeValues i).val.value) =
      (fun i => codedNameEval G (edgeNames i)) := by
    funext i
    fin_cases i
    · exact (codedNameEval_codedCheck G t.val htG _).symm
    · exact (codedNameEval_codedCheck G t.val htG _).symm
    · exact (codedNameEval_codedCheck G t.val htG _).symm
    · exact hValue.symm
  rw [hEdgeEval] at hEdgeCode
  have hEdgeNames (i : Fin 4) : edgeNames i ∈ M := by
    fin_cases i
    · exact (hcheck _ htM _ hω).1
    · exact (hcheck _ htM _ hBM).1
    · exact (hcheck _ htM _ hJ0).1
    · exact hGamma
  have hTruth : LogicalTruth M F := (forcing_truth_of_zf_model_generic hM hZF hω hP hO F hg).2
  obtain ⟨qA,hqA,hAutoForce⟩ :=
    (hTruth currentAutomorphismCode ![codedCheck t.val omega.value,Gamma] hAutoNames).mpr hAutoCode
  obtain ⟨qD,hqD,hDefForce⟩ := (hTruth finiteStageDefinitionCode ![R,Gamma] hDefNames).mpr hDefCode
  obtain ⟨qE,hqE,hEdgeForce⟩ := (hTruth baseEdgeCode edgeNames hEdgeNames).mpr hEdgeCode
  obtain ⟨pA,hpA,hpAA,hpAt⟩ := F.directed qA hqA t ht
  obtain ⟨pD,hpD,hpDA,hpDD⟩ := F.directed pA hpA qD hqD
  obtain ⟨p,hpF,hppD,hppE⟩ := F.directed pD hpD qE hqE
  exact ⟨hJ0,p,hpF,hppD.trans (hpDA.trans hpAt),
    forces_mono _ _ _ (hppD.trans (hpDA.trans hpAA)) hAutoForce,
    forces_mono _ _ _ (hppD.trans hpDD) hDefForce,
    forces_mono _ _ _ hppE hEdgeForce⟩

/-- Select one real name and only original ordinal parameters for the same
actual graph, then force all three source assertions on that canonical name.
No arbitrary graph-name substitution or desired definition/forcing premise. -/
theorem exists_name_forcing_source_assertions {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (t : CodedCondition P) (ht : t ∈ F) (R Seed : ZFSet) (hRM : R ∈ M)
    (hSem : CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet P F} t R Seed)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ,
      realSet X ∈ codedExtension M {q | q ∈ genericFilterSet P F} ∧ ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : Persistent rho) (hz : jump ⊥ ∈ I)
    (B : Set ℕ) (hBM : realSet B ∈ M) (hBI : ofSet B ∈ I)
    (hImage : (rho ⟨ofSet B,hBI⟩).val = jump ⊥) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    realSet (setJump ∅) ∈ M ∧
    ∃ W : Set ℕ, realSet W ∈ extensionRealObjects M G ∧
    ∃ tau ∈ M, codedNameEval G tau = realSet W ∧
    ∃ k : ℕ, ∃ a : Fin k → Ordinal, (∀ i, (a i).toZFSet ∈ M) ∧
    ∃ b : Ordinal, b.toZFSet ∈ M ∧
    ∃ phi : CodedCohen.Formula (k+3),
      let v : Fin (k+2) → ZFSet := Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i).toZFSet))
      let Gamma := canonicalGraphName (P := P) {x | x ∈ M} t.val Seed b phi v
      (∀ i, v i ∈ M) ∧
      (∀ i, codedNameEval G (v i) ∈ DefinableSubsets.realHierarchy (extensionRealObjects M G) b) ∧
      Gamma ∈ M ∧ codedNameEval G Gamma = canonicalDegreeMapGraph hI rho ∧
      ∃ p ∈ F, p ≤ t ∧
        Forces {x | x ∈ M} currentAutomorphismCode ![codedCheck t.val omega.value,Gamma] p ∧
        Forces {x | x ∈ M} finiteStageDefinitionCode ![R,Gamma] p ∧
        Forces {x | x ∈ M} baseEdgeCode
          ![codedCheck t.val omega.value,codedCheck t.val (realSet B),
            codedCheck t.val (realSet (setJump ∅)),Gamma] p := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  have hPropsCopy := hProps
  obtain ⟨hc,hM,hT,_,_,hω,_,hP,hO,hcheck,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have htM := hM _ hP t.mem
  have htG : t.val ∈ G := (mem_genericFilterSet P F _).mpr ⟨t,ht,rfl⟩
  have hMN := subset_codedExtension M G t.val htG (fun x hx => (hcheck _ htM x hx).1)
  have hNZF := codedExtension_model_membershipZFTheory_zf hM hZF hω hP hO F hg
  obtain ⟨W,hWR,tau,htau,hTauValue,k,a,ha,b,hb,phi,hv,hvB,hGamma,hValue⟩ :=
    NativeCanonicalGraphRealization.exists_canonical_graph_name hc hM hZF hω G t htM htG R Seed
      hRM hSem hNZF (hMN hω) hCover hI rho hp hz
  obtain ⟨hJ0,p,hpF,hpt,hAuto,hDef,hEdge⟩ := exists_forces_all_of_canonical_graph_value
    hProps F hg t ht R Seed hRM hSem hCover hI rho hp hz B hBM hBI hImage _ hGamma hValue
  exact ⟨hJ0,W,hWR,tau,htau,hTauValue,k,a,ha,b,hb,phi,hv,hvB,hGamma,hValue,p,hpF,hpt,hAuto,hDef,hEdge⟩

/-- Preserve the entire original graph as a fourth assertion on the actually
selected canonical new graph. Old-map agreement is consumed through genuine
whole-graph inclusion, independently of current automorphism recognition. -/
theorem exists_name_forcing_source_assertions_and_extension
    {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (t : CodedCondition P) (ht : t ∈ F) (R Seed : ZFSet) (hRM : R ∈ M)
    (hSem : CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet P F} t R Seed)
    {I : Order.Ideal ClassicalDegree}
    (hCover : ∀ d, d ∈ I ↔ ∃ X : Set ℕ,
      realSet X ∈ codedExtension M {q | q ∈ genericFilterSet P F} ∧ ofSet X = d)
    (hI : (I : Set ClassicalDegree).Countable) (rho : I ≃o I)
    (hp : Persistent rho) (hz : jump ⊥ ∈ I)
    (B : Set ℕ) (hBM : realSet B ∈ M) (hBI : ofSet B ∈ I)
    (hImage : (rho ⟨ofSet B,hBI⟩).val = jump ⊥)
    {I0 : Order.Ideal ClassicalDegree}
    (hI0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0)
    (hI0I : I0 ≤ I)
    (hExt : ∀ a : I0, (rho ⟨a.val,hI0I a.property⟩).val = (rho0 a).val)
    (hOld : canonicalDegreeMapGraph hI0 rho0 ∈ M) :
    let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
    realSet (setJump ∅) ∈ M ∧
    ∃ W : Set ℕ, realSet W ∈ extensionRealObjects M G ∧
    ∃ tau ∈ M, codedNameEval G tau = realSet W ∧
    ∃ k : ℕ, ∃ a : Fin k → Ordinal, (∀ i, (a i).toZFSet ∈ M) ∧
    ∃ b : Ordinal, b.toZFSet ∈ M ∧
    ∃ phi : CodedCohen.Formula (k+3),
      let v : Fin (k+2) → ZFSet := Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i).toZFSet))
      let Gamma := canonicalGraphName (P := P) {x | x ∈ M} t.val Seed b phi v
      (∀ i, v i ∈ M) ∧
      (∀ i, codedNameEval G (v i) ∈ DefinableSubsets.realHierarchy (extensionRealObjects M G) b) ∧
      Gamma ∈ M ∧ codedNameEval G Gamma = canonicalDegreeMapGraph hI rho ∧
      ∃ q ∈ F, q ≤ t ∧
        Forces {x | x ∈ M} currentAutomorphismCode ![codedCheck t.val omega.value,Gamma] q ∧
        Forces {x | x ∈ M} finiteStageDefinitionCode ![R,Gamma] q ∧
        Forces {x | x ∈ M} baseEdgeCode
          ![codedCheck t.val omega.value,codedCheck t.val (realSet B),
            codedCheck t.val (realSet (setJump ∅)),Gamma] q ∧
        Forces {x | x ∈ M} PersistentGraphExtensionForcing.graphSubsetCode
          ![codedCheck t.val (canonicalDegreeMapGraph hI0 rho0),Gamma] q := by
  obtain ⟨hJ0,W,hWR,tau,htau,hTauValue,k,a,ha,b,hb,phi,hv,hvB,hGamma,hValue,
      p,hpF,hpt,hAuto,hDef,hEdge⟩ :=
    exists_name_forcing_source_assertions
      hProps F hg t ht R Seed hRM hSem hCover hI rho hp hz B hBM hBI hImage
  obtain ⟨q,hqF,hqp,hSubset⟩ :=
    PersistentGraphExtensionForcing.exists_forces_old_graph_subset_of_extension
      hProps F hg t p ht hpF hI0 hI rho0 rho hI0I hExt hOld _ hGamma hValue
  exact ⟨hJ0,W,hWR,tau,htau,hTauValue,k,a,ha,b,hb,phi,hv,hvB,hGamma,hValue,
    q,hqF,hqp.trans hpt,forces_mono _ _ _ hqp hAuto,
    forces_mono _ _ _ hqp hDef,forces_mono _ _ _ hqp hEdge,hSubset⟩

end TuringJump.Models.Canonical.GraphNameSelection
