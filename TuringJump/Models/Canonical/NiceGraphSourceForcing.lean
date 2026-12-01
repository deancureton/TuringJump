module

public import TuringJump.Models.Canonical.GraphNameSelection
public import TuringJump.Models.Canonical.GraphNiceParameterTransport
public import TuringJump.Models.Canonical.RealNameNormalization
public import TuringJump.Models.Canonical.GraphNameSourceLift
public import TuringJump.Models.IndexedCohen.SemanticTransport

/-! Actual selection, nice-real normalization, canonical source-name lifting
and ambient forcing, all inside the same canonical counting hull. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen IndexedCohen.Coding
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing PersistentGraphExtensionForcing

/-- Four actual source assertions, with the entire original graph retained. -/
def SourceCanonicalFour (P : ZFSet) [Preorder (CodedCondition P)]
    (top : CodedCondition P) (R Gamma H0 : ZFSet) (B : Set ℕ) (p : CodedCondition P) : Prop :=
  Forces Set.univ currentAutomorphismCode ![codedCheck top.val omega.value,Gamma] p ∧
  Forces Set.univ finiteStageDefinitionCode ![R,Gamma] p ∧
  Forces Set.univ baseEdgeCode
    ![codedCheck top.val omega.value,codedCheck top.val (realSet B),codedCheck top.val (realSet (setJump ∅)),Gamma] p ∧
  Forces Set.univ graphSubsetCode ![codedCheck top.val H0,Gamma] p

/-- The normalized canonical graph is actually selected and forced in the
original source. Nice name, full fresh column, source ordinal parameters and
canonical graph syntax are conclusions, rather than desired-object inputs. -/
theorem exists_nice_canonical_source_forcing
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let U := realDefinitionFunctions (P := conditionSet (columnIndexSet realColumnBase)) extra
    letI := membershipExpansionStructure
      (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
      (candidateTripleGroundFunctions p0 U)
    letI := realColumnBase_uncountable
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk (columnIndexSet realColumnBase) ∈ expandedMembershipReduct T)
      (hP : SetUniverse.mk (conditionSet (columnIndexSet realColumnBase)) ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := conditionSet (columnIndexSet realColumnBase))) ∈ expandedMembershipReduct T)
      (hp0 : SetUniverse.mk p0.val ∈ expandedMembershipReduct T)
      (_hHull : SourceFreshColumnHullRealization (expandedMembershipReduct T))
      (A : ZFSet)
      (_hGround : let Pc : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
        letI := movingConditionPreorder e Pc
        FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A)
      (R Seed H0 Bs Js : expandedMembershipReduct T)
      (_hR : R.val.value = realCollectionName p0 (candidateRealNames p0))
      (_hSeed : Seed.val.value = codedRealSeedName p0.val R.val.value)
      (B : Set ℕ) (_hBs : Bs.val.value = realSet B) (_hJs : Js.val.value = realSet (setJump ∅)),
      let Ic : expandedMembershipReduct T := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
      let Pc : expandedMembershipReduct T := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
      let Top : HullCondition (expandedMembershipReduct T) (conditionSet (columnIndexSet realColumnBase)) := ⟨p0,hp0⟩
      let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
      ∀ F : Order.PFilter (CodedCondition (conditionSet (collapseElement e Ic))),
        L Top ∈ F →
        (∀ D ∈ transitiveModelSet e, CodedDense (conditionSet (collapseElement e Ic)) D → ∃ q ∈ F, q.val ∈ D) →
        let G : Set ZFSet := {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) F}
        CanonicalFirstNameSemantics (transitiveModelSet e) G (L Top) (collapseElement e R) (collapseElement e Seed) →
        ∀ (I : Order.Ideal ClassicalDegree) (hCount : (I : Set ClassicalDegree).Countable) (rho : I ≃o I),
          (∀ d, d ∈ I ↔ ∃ X : Set ℕ, realSet X ∈ codedExtension (transitiveModelSet e) G ∧ ClassicalDegree.ofSet X = d) →
          ClassicalDegree.Persistent rho → ClassicalDegree.jump ⊥ ∈ I →
          ∀ hBI : ClassicalDegree.ofSet B ∈ I,
          (rho ⟨ClassicalDegree.ofSet B,hBI⟩).val = ClassicalDegree.jump ⊥ →
          ∀ (I0 : Order.Ideal ClassicalDegree) (hCount0 : (I0 : Set ClassicalDegree).Countable) (rho0 : I0 ≃o I0),
          ∀ hI0I : I0 ≤ I,
          (∀ a : I0, (rho ⟨a.val,hI0I a.property⟩).val = (rho0 a).val) →
          collapseElement e H0 = canonicalDegreeMapGraph hCount0 rho0 →
          ∃ q : HullCondition (expandedMembershipReduct T) (conditionSet (columnIndexSet realColumnBase)),
            q ≤ Top ∧ L q ∈ F ∧ ∃ tau : expandedMembershipReduct T,
            ∃ hNu : SetUniverse.mk (niceColumnParameter realColumnBase q.val tau.val.value) ∈ expandedMembershipReduct T,
            ∃ hj : ∀ n, SetUniverse.mk (columnEmbedding realColumnBase
                (niceFreshColumn realColumnBase q.val tau.val.value) n).val ∈ expandedMembershipReduct T,
              let nu : expandedMembershipReduct T := ⟨⟨niceColumnParameter realColumnBase q.val tau.val.value⟩,hNu⟩
              let jc := collapsedColumnEmbedding e Ic (columnEmbedding realColumnBase
                (niceFreshColumn realColumnBase q.val tau.val.value)) hj
              ForcesEq q.val tau.val.value nu.val.value ∧
              (niceColumnSupport realColumnBase q.val tau.val.value).Countable ∧
              (∀ n, columnEmbedding realColumnBase (niceFreshColumn realColumnBase q.val tau.val.value) n ∉
                niceColumnSupport realColumnBase q.val tau.val.value) ∧
              HasNiceShape (⊤ : Condition (collapseElement e Ic)) (collapseElement e nu) ∧
              columnIndexFunctionGraph jc ∈ transitiveModelSet e ∧ columnName jc ∈ transitiveModelSet e ∧
              (∀ n, jc n ∉ protectedSupport (collapseElement e nu) (⊤ : Condition (collapseElement e Ic))
                ((orderEquiv (collapseElement e Ic)).symm (L q))) ∧
              ∃ beta : Ordinal, ∃ k : ℕ, ∃ alpha : Fin k → Ordinal,
              ∃ phi : CodedCohen.Formula (k+3), ∃ Gamma : expandedMembershipReduct T,
                Gamma.val.value = ambientCanonicalGraphName p0 beta phi
                  (normalizedCanonicalParameters p0 nu.val.value (fun i => (alpha i).toZFSet)) ∧
                codedNameEval G (collapseElement e Gamma) = canonicalDegreeMapGraph hCount rho ∧
                SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0 R.val.value
                  Gamma.val.value H0.val.value B q.val := by
  classical
  let U := realDefinitionFunctions (P := conditionSet (columnIndexSet realColumnBase)) extra
  let := membershipExpansionStructure
    (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
    (candidateTripleGroundFunctions p0 U)
  let := realColumnBase_uncountable
  dsimp only
  intro T e hn hw hI hP hOS hp0 hHull A hGround R Seed H0 Bs Js hR hSeed B hBs hJs
  let S := expandedMembershipReduct T
  let Ic : S := ⟨⟨columnIndexSet realColumnBase⟩,hI⟩
  let Pc : S := ⟨⟨conditionSet (columnIndexSet realColumnBase)⟩,hP⟩
  let Top : HullCondition S (conditionSet (columnIndexSet realColumnBase)) := ⟨p0,hp0⟩
  let L := movingIndexedCohenConditionOrderIso e hn Ic Pc rfl
  intro F htF hg hSem I hCount rho hCover hPersistent hz hBI hImage I0 hCount0 rho0 hI0I hExt hH0
  let M := transitiveModelSet e
  let G : Set ZFSet := {q | q ∈ genericFilterSet (conditionSet (collapseElement e Ic)) F}
  have hGroundLiteral : FixedLogicalGroundProperties (P := conditionSet (collapseElement e Ic)) M A := by
    have h := hGround
    change @FixedLogicalGroundProperties (collapseElement e Pc) (movingConditionPreorder e Pc) M A at h
    rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at h
    exact (IndexedCohen.SemanticTransport.fixedLogicalGroundProperties_of_conditionSet_eq _ _
      (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl) M A).mp h
  have hReal (x : S) (X : Set ℕ) (hx : x.val.value = realSet X) : collapseElement e x = realSet X := by
    exact (modelCollapse_internalReal e hn ⟨x,hx.symm ▸ realSet_subset_omega X⟩).trans hx
  have hBM : realSet B ∈ M := (hReal Bs B hBs) ▸ (collapseElementEquiv e Bs).property
  have hOldM : canonicalDegreeMapGraph hCount0 rho0 ∈ M := hH0 ▸ (collapseElementEquiv e H0).property
  obtain ⟨_,W,hWR,tauNative,hTauM,hTauVal,k,a,ha,b,hb,phi,hv,hvB,hGammaM,hGammaVal,
      p,hpF,hpt,hAuto,hDef,hEdge,hOld⟩ :=
    Canonical.GraphNameSelection.exists_name_forcing_source_assertions_and_extension
      hGroundLiteral F hg (L Top) htF (collapseElement e R) (collapseElement e Seed)
      (collapseElementEquiv e R).property hSem hCover hCount rho hPersistent hz B hBM hBI hImage
      hCount0 rho0 hI0I hExt hOldM
  let tau := (collapseElementEquiv e).symm (⟨⟨tauNative⟩,hTauM⟩ : membershipSetStructure M)
  have hTauCollapse : collapseElement e tau = tauNative :=
    congrArg (fun x : membershipSetStructure M => x.val.value) ((collapseElementEquiv e).apply_symm_apply _)
  let r := L.symm p
  have hrF : L r ∈ F := by simpa only [r,OrderIso.apply_symm_apply] using hpF
  have hRealVal : codedNameEval G (collapseElement e tau) ⊆ omega.value := by
    rw [hTauCollapse,hTauVal]
    exact realSet_subset_omega W
  obtain ⟨q,hqr,hqF,hsub,hNu,hj,hShape,hNuM,hJGraph,hJName,hEq,hFresh,hEval⟩ :=
    exists_nice_fresh_normalization_of_canonical_native_real p0 U T e hn hw hI hP hOS hHull A hGround
      r tau F hrF hg hRealVal
  obtain ⟨_,_,_,_,hSourceEq,hSourceCount,hSourceFresh⟩ := hHull q tau hsub
  let nu : S := ⟨⟨niceColumnParameter realColumnBase q.val tau.val.value⟩,hNu⟩
  have hqp : L q ≤ p := by simpa only [r,OrderIso.apply_symm_apply] using L.monotone hqr
  have hqt : q ≤ Top := by
    apply L.le_iff_le.mp
    exact hqp.trans hpt
  have hqTop : L q ≤ L Top := hqp.trans hpt
  have hEqNative : ForcesEq (L q) tauNative (collapseElement e nu) := hTauCollapse ▸ hEq
  obtain ⟨hOldGammaM,hNewGammaM,hGraphEq,hValues,hAutoNew,hDefNew,hEdgeNew⟩ :=
    CanonicalGraphNiceParameterTransport.transport_canonical_graph_real_parameter
      hGroundLiteral F hg (L Top) htF (collapseElement e R) (collapseElement e Seed)
      (collapseElementEquiv e R).property hSem (L q) hqF hqTop b hb
      (fun i => (a i).toZFSet) ha phi tauNative (collapseElement e nu) hTauM hNuM hEqNative B hBM
      (forces_mono _ _ _ hqp hAuto) (forces_mono _ _ _ hqp hDef) (forces_mono _ _ _ hqp hEdge)
  let oldGamma := canonicalGraphName (P := conditionSet (collapseElement e Ic)) {x | x ∈ M}
    (L Top).val (collapseElement e Seed) b phi
      (Fin.cons (collapseElement e R) (Fin.cons tauNative (fun i => codedCheck (L Top).val (a i).toZFSet)))
  let newGamma := canonicalGraphName (P := conditionSet (collapseElement e Ic)) {x | x ∈ M}
    (L Top).val (collapseElement e Seed) b phi
      (Fin.cons (collapseElement e R) (Fin.cons (collapseElement e nu) (fun i => codedCheck (L Top).val (a i).toZFSet)))
  have hNewValue : codedNameEval G newGamma = canonicalDegreeMapGraph hCount rho := hValues.symm.trans hGammaVal
  have hPropsCopy := hGroundLiteral
  obtain ⟨hc,hMt,hT,_,_,hOmega,_,hPM,hOM,hcheck,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have hTopM := hMt _ hPM (L Top).mem
  have hOldCheckM := (hcheck _ hTopM _ hOldM).1
  have hOldNew : Forces {x | x ∈ M} graphSubsetCode
      ![codedCheck (L Top).val (canonicalDegreeMapGraph hCount0 rho0),newGamma] (L q) := by
    exact (forces_congr_iff_of_forcesEq_zf hc hMt hZF hOmega hPM hOM graphSubsetCode
      ![codedCheck (L Top).val (canonicalDegreeMapGraph hCount0 rho0),oldGamma]
      ![codedCheck (L Top).val (canonicalDegreeMapGraph hCount0 rho0),newGamma]
      (by intro i; fin_cases i; exact hOldCheckM; exact hOldGammaM)
      (by intro i; fin_cases i; exact hOldCheckM; exact hNewGammaM) (L q)
      (by intro i; fin_cases i; exact forcesEq_refl (L q) (codedCheck (L Top).val (canonicalDegreeMapGraph hCount0 rho0)); exact hGraphEq)).mp (forces_mono _ _ _ hqp hOld)
  obtain ⟨beta,hBeta,hBetaCollapse,alpha,hAlpha,hAlphaCollapse,Gamma,hGammaSource,hGammaCollapse⟩ :=
    exists_source_normalized_canonicalGraphName p0 extra T e hn hP hOS hp0 R Seed nu hR hSeed b hb a ha phi
  have hGammaLiteral : collapseElement e Gamma = newGamma := by
    have h := hGammaCollapse
    rw [movingIndexedCohenConditionPreorder_eq e hn Ic Pc rfl] at h
    rw [IndexedCohen.SemanticTransport.canonicalGraphName_of_conditionSet_eq _ _
      (collapseElement_indexedCohenConditionSet e hn Ic Pc rfl)] at h
    exact h
  have hFourNativeAuto : Forces {x | x ∈ M} currentAutomorphismCode
      ![codedCheck (L Top).val omega.value,collapseElement e Gamma] (L q) := hGammaLiteral.symm ▸ hAutoNew
  have hFourNativeDef : Forces {x | x ∈ M} finiteStageDefinitionCode
      ![collapseElement e R,collapseElement e Gamma] (L q) := hGammaLiteral.symm ▸ hDefNew
  have hFourNativeEdge : Forces {x | x ∈ M} baseEdgeCode
      ![codedCheck (L Top).val omega.value,codedCheck (L Top).val (realSet B),
        codedCheck (L Top).val (realSet (setJump ∅)),collapseElement e Gamma] (L q) := hGammaLiteral.symm ▸ hEdgeNew
  have hFourNativeOld : Forces {x | x ∈ M} graphSubsetCode
      ![codedCheck (L Top).val (collapseElement e H0),collapseElement e Gamma] (L q) := by
    rw [hH0,hGammaLiteral]
    exact hOldNew
  obtain ⟨hCheckS,hUncheckS⟩ := canonicalCounting_check_closure p0 U T
  let TopS := hullConditionElement Top
  let Om : S := ⟨omega,hw⟩
  let C (x : S) : S := ⟨⟨codedCheck p0.val x.val.value⟩,hCheckS TopS x⟩
  have hC (x : S) : collapseElement e (C x) = codedCheck (L Top).val (collapseElement e x) :=
    collapseElement_check e hCheckS hUncheckS TopS x
  have hOm : collapseElement e Om = omega.value := collapseElement_omega e hn hw
  have hBsFix := hReal Bs B hBs
  have hJsFix := hReal Js (setJump ∅) hJs
  have hLift (n : ℕ) (code : CodedCohen.Formula n) (v : Fin n → S)
      (names : Fin n → ZFSet) (he : (fun i => collapseElement e (v i)) = names)
      (hForce : Forces {x | x ∈ M} code names (L q)) :
      Forces Set.univ code (fun i => (v i).val.value) q.val := by
    apply (logicalForcing_nativeIndexedCohen_moving_collapse (columnIndexSet realColumnBase)
      (candidateTripleGroundFunctions p0 U) (candidateTripleGroundFunctions_pair p0 U)
      T e hn hI hP hOS code v q).mpr
    rw [he]
    exact hForce
  have hAutoSource := hLift 2 currentAutomorphismCode ![C Om,Gamma] _
    (by funext i; fin_cases i; exact (hC Om).trans (by rw [hOm]; rfl); rfl) hFourNativeAuto
  have hDefSource := hLift 2 finiteStageDefinitionCode ![R,Gamma] _
    (by funext i; fin_cases i <;> rfl) hFourNativeDef
  have hEdgeSource := hLift 4 baseEdgeCode ![C Om,C Bs,C Js,Gamma] _
    (by funext i; fin_cases i
        exact (hC Om).trans (by rw [hOm]; rfl)
        exact (hC Bs).trans (by rw [hBsFix]; rfl)
        exact (hC Js).trans (by rw [hJsFix]; rfl)
        rfl) hFourNativeEdge
  have hOldSource := hLift 2 graphSubsetCode ![C H0,Gamma] _
    (by funext i; fin_cases i; exact hC H0; rfl) hFourNativeOld
  have hAutoRaw : (fun i => ((![C Om,Gamma] : Fin 2 → S) i).val.value) =
      ![codedCheck p0.val omega.value,Gamma.val.value] := by funext i; fin_cases i <;> rfl
  have hDefRaw : (fun i => ((![R,Gamma] : Fin 2 → S) i).val.value) = ![R.val.value,Gamma.val.value] := by
    funext i; fin_cases i <;> rfl
  have hEdgeRaw : (fun i => ((![C Om,C Bs,C Js,Gamma] : Fin 4 → S) i).val.value) =
      ![codedCheck p0.val omega.value,codedCheck p0.val (realSet B),codedCheck p0.val (realSet (setJump ∅)),Gamma.val.value] := by
    funext i
    fin_cases i
    · rfl
    · exact congrArg (codedCheck p0.val) hBs
    · exact congrArg (codedCheck p0.val) hJs
    · rfl
  have hOldRaw : (fun i => ((![C H0,Gamma] : Fin 2 → S) i).val.value) =
      ![codedCheck p0.val H0.val.value,Gamma.val.value] := by funext i; fin_cases i <;> rfl
  refine ⟨q,hqt,hqF,tau,hNu,hj,hSourceEq,hSourceCount,hSourceFresh,hShape,hJGraph,hJName,hFresh,beta,k,alpha,phi,Gamma,hGammaSource,?_,?_⟩
  · rw [hGammaLiteral]
    exact hNewValue
  · exact ⟨hAutoRaw ▸ hAutoSource,hDefRaw ▸ hDefSource,hEdgeRaw ▸ hEdgeSource,hOldRaw ▸ hOldSource⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
