module

import TuringJump.Models.Collapse.Ordinal

public import TuringJump.Models.Canonical.DefinableGraphName
public import TuringJump.Models.Canonical.RealDefinitionGround

/-! Actual finite-definition names move through the same expanded hull,
with the original ordinal replaced by its actual collapsed rank. All finite
tuple and candidate-name retention is constructed from existing operators. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language
open CodedCohen (Formula)

variable {P : ZFSet} [Preorder (CodedCondition P)]

private theorem function_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (j : ℕ) (a b : expandedMembershipReduct T),
      SetUniverse.mk (f j a.val.value b.val.value) ∈ expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T j a b
  exact T.toSubstructure.fun_mem
    (Sum.inr (⟨j,rfl⟩ : membershipExpansionLanguage.Functions 2))
    ![a.val,b.val] (by intro i; exact Fin.cases a.property (fun k => Fin.cases b.property (fun l => Fin.elim0 l) k) i)

/-- The actual finite tuple is coded inside this same hull; the indexed
candidate operator retains its original separation name. -/
theorem finiteCandidate_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      {n} (phi : Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (sigma : expandedMembershipReduct T),
      SetUniverse.mk (candidate (P := P) Set.univ phi (fun i => (v i).val.value)
        sigma.val.value) ∈ expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T hn n phi v sigma
  let idx := Encodable.encode ((⟨n+1,phi⟩ : Σ n, Formula n),0)+2
  obtain ⟨j,hj⟩ := hfH (idx+4)
  have hh := function_mem_hull f T j
    (CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v) sigma
  rw [hj,hierarchyFunctions_defOperators] at hh
  simpa only [idx,CodedCohen.valuationCodeHull_value,EquivariantCollapse.collapseFunctions_candidate] using hh

/-- Construct a retained original canonical finite-definition name and prove
its exact native identity at the moved ordinal. No desired graph, name-value,
native-stage closure or original predecessor-coverage premise is supplied. -/
theorem exists_hull_canonicalGraphName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b)
    (hfU : ∀ k, ∃ j, ∀ a b, f j a b = MovingUnionNameCollapse.collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (top seed O : expandedMembershipReduct T) (o : Ordinal) (_hO : O.val.value = o.toZFSet)
      {n} (phi : Formula (n+1)) (v : Fin n → expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∃ W : expandedMembershipReduct T,
        W.val.value = canonicalGraphName (P := P) Set.univ top.val.value seed.val.value o
          phi (fun i => (v i).val.value) ∧
        collapseElement e W = canonicalGraphName (P := collapseElement e Pcode)
          {x | x ∈ transitiveModelSet e} (collapseElement e top) (collapseElement e seed)
          (collapseElement e O).rank phi (fun i => collapseElement e (v i)) := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS top seed O o hO n phi v
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  obtain ⟨Stage,hStage,hStageCollapse⟩ := exists_hull_canonicalHierarchyName_moving
    f hfPair hfH hfU T e hn hPS hOS top seed o O hO
  let W : expandedMembershipReduct T :=
    ⟨⟨candidate (P := P) Set.univ phi (fun i => (v i).val.value) Stage.val.value⟩,
      finiteCandidate_mem_hull f hfH T hn phi v Stage⟩
  refine ⟨W,?_,?_⟩
  · change candidate (P := P) Set.univ phi (fun i => (v i).val.value) Stage.val.value = _
    rw [hStage]
    rfl
  · have hv := Fin.comp_snoc (fun z : expandedMembershipReduct T => z.val.value) v Stage
    change (fun i => ((Fin.snoc v Stage : Fin (n+1) → expandedMembershipReduct T) i).val.value) = _ at hv
    have hh := SetForcing.collapseElement_separationName_moving f hfPair T e hn hPS hOS
      (candidateBody phi) (Fin.snoc v Stage) Stage W (by rw [hv]; rfl)
    have hc := Fin.comp_snoc (collapseElement e) v Stage
    change (fun i => collapseElement e ((Fin.snoc v Stage : Fin (n+1) → expandedMembershipReduct T) i)) = _ at hc
    dsimp only at hh ⊢
    simpa only [hc,candidate,hStageCollapse,canonicalGraphName,Function.comp_def] using hh


/-- Every native canonical finite-definition name is an actual member of this
same ground. Tuple, ordinal and name lifts are constructed; no candidate-name
closure or native-stage membership premise is supplied. This names raw finite
formula evaluation; genuine stage-definability also requires its free parameter
values to belong to the stage, which is a separate application obligation. -/
theorem canonicalGraphName_native_mem
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hfH : ∀ k, ∃ j, ∀ a b, f j a b = hierarchyFunctions (P := P) k a b)
    (hfU : ∀ k, ∃ j, ∀ a b, f j a b = MovingUnionNameCollapse.collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ top ∈ transitiveModelSet e, ∀ seed ∈ transitiveModelSet e,
        ∀ o : Ordinal, o.toZFSet ∈ transitiveModelSet e →
        ∀ {n} (phi : Formula (n+1)) (v : Fin n → ZFSet),
          (∀ i, v i ∈ transitiveModelSet e) →
          canonicalGraphName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            top seed o phi v ∈ transitiveModelSet e := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  dsimp only
  intro top htop seed hseed o ho n phi v hv
  have hlift (x : ZFSet) (hx : x ∈ transitiveModelSet e) : ∃ X : S, collapseElement e X = x := by
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hx
    exact ⟨e i,by simpa only [collapseElement,modelCollapse,e.symm_apply_apply] using hi⟩
  obtain ⟨Top,hTop⟩ := hlift top htop
  obtain ⟨Seed,hSeed⟩ := hlift seed hseed
  obtain ⟨O,hO⟩ := hlift o.toZFSet ho
  have hOrdinal := ordinal_of_collapseElement_ordinal e O (hO.symm ▸ ZFSet.isOrdinal_toZFSet o)
  have hV : ∀ i : Fin n, ∃ V : S, collapseElement e V = v i := fun i => hlift (v i) (hv i)
  choose V hV using hV
  obtain ⟨W,_,hW⟩ := exists_hull_canonicalGraphName_moving f hfPair hfH hfU T e hn hPS hOS
    Top Seed O O.val.value.rank hOrdinal.toZFSet_rank_eq.symm phi V
  have hWM : collapseElement e W ∈ transitiveModelSet e := (collapseElementEquiv e W).property
  have hTuple : (fun i => collapseElement e (V i)) = v := funext hV
  simpa only [hW,hTop,hSeed,hO,Ordinal.rank_toZFSet,hTuple] using hWM

/-- The concrete same-ground function family contains every canonical stage
operator and selected predecessor witness. -/
theorem realDefinitionFunctions_contains_hierarchy
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    ∀ k, ∃ j, ∀ a b, realDefinitionFunctions (P := P) extra j a b = hierarchyFunctions (P := P) k a b := by
  intro k
  obtain ⟨j,hj⟩ := movingZfcHierarchy_contains (P := P)
    (rankOperators (realDefinitionOperators (P := P) extra)) (2*k)
  exact ⟨j,fun a b => (hj a b).trans (hierarchyCollapseFunctions_even k a b)⟩

theorem realDefinitionFunctions_contains_union
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    ∀ k, ∃ j, ∀ a b, realDefinitionFunctions (P := P) extra j a b =
      MovingUnionNameCollapse.collapseFunctions (P := P) k a b := by
  intro k
  obtain ⟨j,hj⟩ := movingZfcHierarchy_contains (P := P)
    (rankOperators (realDefinitionOperators (P := P) extra)) (2*k+1)
  exact ⟨j,fun a b => (hj a b).trans (hierarchyCollapseFunctions_odd k a b)⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
