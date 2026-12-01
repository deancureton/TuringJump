module

public import TuringJump.Models.Canonical.GraphNameForcingCongruence
public import TuringJump.Models.Persistent.GraphBaseEdgeForcing
public import TuringJump.Models.ZF.ForcingCongruence

/-! Replacing the selected real-name parameter by a forced-equal nice name
preserves the same canonical graph value and all three original-model forcing
assertions. Native name closure and canonical congruence are derived. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.CanonicalGraphNiceParameterTransport
open FirstOrder SetForcing DefinabilityName DefinabilityName.CanonicalCollapse
open PersistentGraphDefinitionForcing PersistentGraphBaseEdgeForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

private theorem forces_pair_last_congr {M : ZFSet}
    (hc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (p : CodedCondition P) (phi : CodedCohen.Formula 2) (x old new : ZFSet)
    (hx : x ∈ M) (ho : old ∈ M) (hn : new ∈ M) (he : ForcesEq p old new) :
    Forces {z | z ∈ M} phi ![x,old] p ↔ Forces {z | z ∈ M} phi ![x,new] p :=
  forces_congr_iff_of_forcesEq_zf hc hM hZF hω hP hO phi _ _
    (fun i => Fin.cases hx (fun j => Fin.cases ho (fun z => Fin.elim0 z) j) i)
    (fun i => Fin.cases hx (fun j => Fin.cases hn (fun z => Fin.elim0 z) j) i) p
    (fun i => Fin.cases (forcesEq_refl p x) (fun j => Fin.cases he (fun z => Fin.elim0 z) j) i)

private theorem forces_quad_last_congr {M : ZFSet}
    (hc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (p : CodedCondition P) (phi : CodedCohen.Formula 4) (x y z old new : ZFSet)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) (ho : old ∈ M) (hn : new ∈ M)
    (he : ForcesEq p old new) :
    Forces {t | t ∈ M} phi ![x,y,z,old] p ↔ Forces {t | t ∈ M} phi ![x,y,z,new] p := by
  apply forces_congr_iff_of_forcesEq_zf hc hM hZF hω hP hO phi _ _ ?_ ?_ p ?_
  · intro i
    fin_cases i; exact hx; exact hy; exact hz; exact ho
  · intro i
    fin_cases i; exact hx; exact hy; exact hz; exact hn
  · intro i
    fin_cases i; exact forcesEq_refl p x; exact forcesEq_refl p y; exact forcesEq_refl p z; exact he

/-- Actual transport at the same original condition, preserving the original
canonical R/seed/check anchor while only the real-name slot changes. The term
`nu` may be the actually selected nice name; no nice-operator identity is used. -/
theorem transport_canonical_graph_real_parameter {M A : ZFSet}
    (hProps : FixedLogicalGroundProperties (P := P) M A)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D)
    (t : CodedCondition P) (ht : t ∈ F) (R seed : ZFSet) (hRM : R ∈ M)
    (hSem : CanonicalFirstNameSemantics M {q | q ∈ genericFilterSet P F} t R seed)
    (p : CodedCondition P) (hp : p ∈ F) (hpt : p ≤ t)
    (b : Ordinal) (hb : b.toZFSet ∈ M) {k : ℕ} (a : Fin k → ZFSet)
    (ha : ∀ i, a i ∈ M) (phi : CodedCohen.Formula (k+3))
    (tau nu : ZFSet) (htau : tau ∈ M) (hnu : nu ∈ M) (heq : ForcesEq p tau nu)
    (B : Set ℕ) (hBM : realSet B ∈ M)
    (hAuto : Forces {x | x ∈ M} currentAutomorphismCode
      ![codedCheck t.val omega.value,
        canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi
          (Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i))))] p)
    (hDef : Forces {x | x ∈ M} finiteStageDefinitionCode
      ![R,canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi
        (Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i))))] p)
    (hEdge : Forces {x | x ∈ M} baseEdgeCode
      ![codedCheck t.val omega.value,codedCheck t.val (realSet B),codedCheck t.val (realSet (setJump ∅)),
        canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi
          (Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i))))] p) :
    let old := canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi
      (Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i))))
    let new := canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi
      (Fin.cons R (Fin.cons nu (fun i => codedCheck t.val (a i))))
    old ∈ M ∧ new ∈ M ∧ ForcesEq p old new ∧
      codedNameEval {q | q ∈ genericFilterSet P F} old =
        codedNameEval {q | q ∈ genericFilterSet P F} new ∧
      Forces {x | x ∈ M} currentAutomorphismCode ![codedCheck t.val omega.value,new] p ∧
      Forces {x | x ∈ M} finiteStageDefinitionCode ![R,new] p ∧
      Forces {x | x ∈ M} baseEdgeCode
        ![codedCheck t.val omega.value,codedCheck t.val (realSet B),codedCheck t.val (realSet (setJump ∅)),new] p := by
  dsimp only
  let oldParameters : Fin (k+2) → ZFSet :=
    Fin.cons R (Fin.cons tau (fun i => codedCheck t.val (a i)))
  let newParameters : Fin (k+2) → ZFSet :=
    Fin.cons R (Fin.cons nu (fun i => codedCheck t.val (a i)))
  let old := canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi oldParameters
  let new := canonicalGraphName (P := P) {x | x ∈ M} t.val seed b phi newParameters
  have hPropsCopy := hProps
  obtain ⟨hc,hM,hT,_,_,hω,_,hP,hO,hcheck,_⟩ := hPropsCopy
  have hZF := ((model_membershipTheory_iff_zf_choice _).mp hT).1
  have htM := hM _ hP t.mem
  have htG : t.val ∈ genericFilterSet P F := (mem_genericFilterSet P F _).mpr ⟨t,ht,rfl⟩
  have hMN := subset_codedExtension M {q | q ∈ genericFilterSet P F} t.val htG
    (fun x hx => (hcheck _ htM x hx).1)
  have hChecks (i) : codedCheck t.val (a i) ∈ M := (hcheck _ htM _ (ha i)).1
  have hOldParams (i) : oldParameters i ∈ M :=
    Fin.cases hRM (fun j => Fin.cases htau hChecks j) i
  have hNewParams (i) : newParameters i ∈ M :=
    Fin.cases hRM (fun j => Fin.cases hnu hChecks j) i
  have hOldM : old ∈ M := ((hSem.2.2.2.2 b (hMN hb)).2.2.2 phi oldParameters hOldParams).1
  have hNewM : new ∈ M := ((hSem.2.2.2.2 b (hMN hb)).2.2.2 phi newParameters hNewParams).1
  have hParamEq (i) : ForcesEq p (oldParameters i) (newParameters i) :=
    Fin.cases (forcesEq_refl p R) (fun j => Fin.cases heq
      (fun i => forcesEq_refl p (codedCheck t.val (a i))) j) i
  have hGraphEq : ForcesEq p old new := forcesEq_canonicalGraphName_of_canonical_ground
    hProps F t ht R seed hSem p hpt b hb phi oldParameters newParameters hOldParams hNewParams hParamEq
  have hVal := (forcesEq_iff_all_model_generics_zf hc hM hZF hω hP hO
    old new hOldM hNewM p).mp hGraphEq F hp hg
  have hOmegaM := (hcheck _ htM _ hω).1
  have hBaseM := (hcheck _ htM _ hBM).1
  have hEmpty : realSet (∅ : Set ℕ) ∈ M := by
    have he : realSet (∅ : Set ℕ) = (finiteOrdinal 0).value := by
      ext z
      simp [realSet,finiteOrdinal_zero_value]
    rw [he]
    exact hM _ hω (finiteOrdinal_mem_omega 0)
  have hJump := ZFOracleComputabilityClosure.jump_realSet_mem hM hZF hω ∅ hEmpty
  have hJumpM := (hcheck _ htM _ hJump).1
  change Forces {x | x ∈ M} currentAutomorphismCode ![codedCheck t.val omega.value,old] p at hAuto
  change Forces {x | x ∈ M} finiteStageDefinitionCode ![R,old] p at hDef
  change Forces {x | x ∈ M} baseEdgeCode
    ![codedCheck t.val omega.value,codedCheck t.val (realSet B),codedCheck t.val (realSet (setJump ∅)),old] p at hEdge
  have hAuto' := (forces_pair_last_congr hc hM hZF hω hP hO p currentAutomorphismCode
    (codedCheck t.val omega.value) old new hOmegaM hOldM hNewM hGraphEq).mp hAuto
  have hDef' := (forces_pair_last_congr hc hM hZF hω hP hO p finiteStageDefinitionCode
    R old new hRM hOldM hNewM hGraphEq).mp hDef
  have hEdge' := (forces_quad_last_congr hc hM hZF hω hP hO p baseEdgeCode
    (codedCheck t.val omega.value) (codedCheck t.val (realSet B))
    (codedCheck t.val (realSet (setJump ∅))) old new hOmegaM hBaseM hJumpM hOldM hNewM hGraphEq).mp hEdge

  exact ⟨hOldM,hNewM,hGraphEq,hVal,hAuto',hDef',hEdge'⟩

end TuringJump.Models.CanonicalGraphNiceParameterTransport
