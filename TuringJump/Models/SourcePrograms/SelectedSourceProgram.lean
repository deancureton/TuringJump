module

public import TuringJump.Models.Canonical.SourceProgramGround
public import TuringJump.Models.SourcePrograms.SourceInsertionProgramImage

/-! A selected source program shared by the initial seed and all later hulls.
The record contains its source data; seed construction, generic presentations,
and program-image realization are proved separately. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree IndexedCohen IndexedCohen.Coding
open CohenProgramImageForcing
attribute [local instance] realColumnBase_uncountable

/-- Flat source witness. Existence is established below from the actual upper
construction for every original automorphism. No native realization is a field. -/
structure SelectedSourceProgram
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (pi : ClassicalDegree ≃o ClassicalDegree) where
  B : Set ℕ
  baseDegree : ofSet B = pi.symm (jump ⊥)
  oldS : membershipLanguage.ElementarySubstructure SetUniverse
  oldEnum : ℕ ≃ oldS
  niceP : HullCondition oldS (conditionSet (columnIndexSet realColumnBase))
  nice_le_top : niceP.val ≤ p0
  tau : oldS
  nu : oldS
  nu_eq : nu.val.value = niceColumnParameter realColumnBase niceP.val tau.val.value
  parameterForcesEq : ForcesEq niceP.val tau.val.value nu.val.value
  support_countable : (niceColumnSupport realColumnBase niceP.val tau.val.value).Countable
  fresh_whole : ∀ n, columnEmbedding realColumnBase
    (niceFreshColumn realColumnBase niceP.val tau.val.value) n ∉
      niceColumnSupport realColumnBase niceP.val tau.val.value
  fresh_halves : ∀ (b : Bool) (n : ℕ), halfColumn (columnEmbedding realColumnBase
    (niceFreshColumn realColumnBase niceP.val tau.val.value)) b n ∉
      niceColumnSupport realColumnBase niceP.val tau.val.value
  half_retention : ∀ b : Bool,
    SetUniverse.mk (columnName (halfColumn (columnEmbedding realColumnBase
      (niceFreshColumn realColumnBase niceP.val tau.val.value)) b)) ∈ oldS ∧
    SetUniverse.mk (columnIndexFunctionGraph (halfColumn (columnEmbedding realColumnBase
      (niceFreshColumn realColumnBase niceP.val tau.val.value)) b)) ∈ oldS
  beta : Ordinal
  arity : ℕ
  ordinals : Fin arity → Ordinal
  formula : CodedCohen.Formula (arity+3)
  graphName : oldS
  graph_eq : graphName.val.value = ambientCanonicalGraphName p0 beta formula
    (normalizedCanonicalParameters p0 nu.val.value (fun i => (ordinals i).toZFSet))
  q : HullCondition oldS (conditionSet (columnIndexSet realColumnBase))
  program_le_nice : q ≤ niceP
  index : ℕ
  forces_four : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
    (realCollectionName p0 (candidateRealNames p0)) graphName.val.value
    (GlobalDegreeExtension.globalGraph pi) B q.val
  forces_program : Forces Set.univ programImageCode
    (programImageNames p0.val B (columnName (halfColumn (columnEmbedding realColumnBase
      (niceFreshColumn realColumnBase niceP.val tau.val.value)) false)) graphName.val.value index) q.val
  forces_four_nice : SourceCanonicalFour (conditionSet (columnIndexSet realColumnBase)) p0
    (realCollectionName p0 (candidateRealNames p0)) graphName.val.value
    (GlobalDegreeExtension.globalGraph pi) B niceP.val

namespace SelectedSourceProgram
variable {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
  {pi : ClassicalDegree ≃o ClassicalDegree}

/-- The original whole fiber; no later hull or real enters its selection. -/
noncomputable def wholeColumn (W : SelectedSourceProgram p0 pi) : ℕ ↪ columnIndexSet realColumnBase :=
  columnEmbedding realColumnBase (niceFreshColumn realColumnBase W.niceP.val W.tau.val.value)

/-- The word is chosen from the original selected source condition. -/
noncomputable def sourceWord (W : SelectedSourceProgram p0 pi) : List Bool :=
  chosenSourceColumnPrefix (halfColumn W.wholeColumn false) W.q.val

/-- The adjusted functional used by the source-program constructions. -/
noncomputable def code (W : SelectedSourceProgram p0 pi) : RelativeCode :=
  Coding.BinaryGeneric.prependFunctionalCode W.sourceWord (RelativeCode.ofNat W.index)


end SelectedSourceProgram

/-- Actual general construction, preserving an arbitrary countable old context.
The source object is selected once; no later parameter or native realization
is assumed in order to construct it. -/
theorem exists_selectedSourceProgram
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    ∃ W : SelectedSourceProgram p0 pi,
      (∀ x ∈ A, SetUniverse.mk x ∈ W.oldS) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ W.oldS) ∧
      (∀ n (a b : W.oldS), SetUniverse.mk (extra n a.val.value b.val.value) ∈ W.oldS) := by
  classical
  let U := realDefinitionFunctions (P := conditionSet (columnIndexSet realColumnBase))
    (freshColumnGroundFunctions (halfColumnHullFunctions realColumnBase extra))
  let := membershipExpansionStructure (logicalClausePredicates (P := conditionSet (columnIndexSet realColumnBase)))
    (candidateTripleGroundFunctions p0 U)
  obtain ⟨B,hB,T,e,hA,hParams,hExtra,hData⟩ :=
    exists_canonical_source_program_ground p0 pi extra A hAc hAt params hp
  obtain ⟨niceP,hNice,tau,nu,hNu,hEq,hCount,hFresh,hHalfFresh,hHalfMem,beta,k,a,phi,Gamma,
      hGamma,q,hq,index,hFour,hProgram,hFourNice⟩ := hData
  let W : SelectedSourceProgram p0 pi :=
    { B := B, baseDegree := hB, oldS := expandedMembershipReduct T, oldEnum := e,
      niceP := niceP, nice_le_top := hNice, tau := tau, nu := nu, nu_eq := hNu,
      parameterForcesEq := hEq, support_countable := hCount, fresh_whole := hFresh,
      fresh_halves := hHalfFresh, half_retention := hHalfMem, beta := beta, arity := k,
      ordinals := a, formula := phi, graphName := Gamma, graph_eq := hGamma,
      q := q, program_le_nice := hq, index := index, forces_four := hFour,
      forces_program := hProgram, forces_four_nice := hFourNice }
  exact ⟨W,hA,hParams,hExtra⟩

/-- Closed realization for every original automorphism. This discharges the
record's existence obligation; it does not assert the later seed or endpoint. -/
theorem selectedSourceProgram_nonempty
    (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (pi : ClassicalDegree ≃o ClassicalDegree) : Nonempty (SelectedSourceProgram p0 pi) := by
  obtain ⟨W,_,_,_⟩ := exists_selectedSourceProgram p0 pi (fun _ _ _ => ∅)
    ∅ (by simp) ZFSet.isTransitive_empty ∅ Set.countable_empty
  exact ⟨W⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
