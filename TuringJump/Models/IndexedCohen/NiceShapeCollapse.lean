module

public import TuringJump.Models.IndexedCohen.ColumnCollapse
public import TuringJump.Models.Canonical.CountingFreshColumnGround

/-! Every raw entry of a source nice name retains its checked-numeral shape
under the actual collapse. This does not identify a native nice-name selector. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder

/-- The two checking closures are actual function-symbol consequences in the
canonical counting hull, independent of all desired name properties. -/
theorem canonicalCounting_check_closure {P : ZFSet} [Preorder (CodedCondition P)]
    (p0 : CodedCondition P) (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let f := SetForcing.candidateTripleGroundFunctions p0 extra
    let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
      (∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ expandedMembershipReduct T) ∧
      (∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ expandedMembershipReduct T) := by
  let f := SetForcing.candidateTripleGroundFunctions p0 extra
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  dsimp only
  intro T
  have hc (n : ℕ) (a b : expandedMembershipReduct T) :
      SetUniverse.mk (f n a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    let := expandedMembershipReductStructure T
    let z : expandedMembershipReduct T := Language.Structure.funMap
      (L := expandedMembershipLanguage)
      (Sum.inr (⟨n,rfl⟩ : membershipExpansionLanguage.Functions 2)) ![a,b]
    exact z.property
  constructor
  · intro t x
    exact hc 1 t x
  · intro t x
    exact hc 9 t x

theorem hasNiceShape_collapse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S)
    (hcheck : ∀ t x : S, SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ S)
    (huncheck : ∀ t x : S, SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ S)
    (I Nu Top : S) (sourceTop : Condition I.val.value)
    (hTop : Top.val.value = code sourceTop)
    (nativeTop : Condition (collapseElement e I))
    (hNativeTop : code nativeTop = collapseElement e Top)
    (hNu : HasNiceShape sourceTop Nu.val.value) :
    HasNiceShape nativeTop (collapseElement e Nu) := by
  intro z hz
  obtain ⟨q,hq,rfl⟩ := (mem_collapseElement e Nu z).mp hz
  obtain ⟨n,p,hShape⟩ := hNu q.val.value hq
  have hparts := elementary_pair_components_mem S
    (codedCheck (code sourceTop) (finiteOrdinal n).value) (code p)
    (show SetUniverse.mk (ZFSet.pair (codedCheck (code sourceTop) (finiteOrdinal n).value)
      (code p)) ∈ S from (congrArg SetUniverse.mk hShape) ▸ q.property)
  let c : S := ⟨⟨codedCheck (code sourceTop) (finiteOrdinal n).value⟩,hparts.1⟩
  let d : S := ⟨⟨code p⟩,hparts.2⟩
  obtain ⟨r,hr⟩ := collapse_code_is_condition e hn I d p rfl
  refine ⟨n,r,?_⟩
  have hp := collapseElement_pair e c d q hShape
  have hc : collapseElement e c = codedCheck (collapseElement e Top) (finiteOrdinal n).value := by
    have h := collapseElement_check e hcheck huncheck Top ⟨finiteOrdinal n,hn n⟩
    rw [collapseElement_numeral e hn n] at h
    simpa only [hTop] using h
  rw [hc,← hr,← hNativeTop] at hp
  exact hp

private theorem code_top_eq_empty (K : ZFSet) : code (⊤ : Condition K) = ∅ := by
  ext z
  simp only [mem_code,Condition.graph_top,Finset.notMem_empty,false_and,exists_false,ZFSet.notMem_empty]

/-- For the actual counting expansion, an actual source nice name becomes a
native nice-shaped name at the native greatest condition. All checking closure
and top-code transport are derived; no native nice-name identity is asserted. -/
theorem niceRealName_canonicalCounting_collapse
    (K : ZFSet) (p0 : CodedCondition (conditionSet K))
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    let f := SetForcing.candidateTripleGroundFunctions p0 extra
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := conditionSet K)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (hI : SetUniverse.mk K ∈ expandedMembershipReduct T)
      (p : CodedCondition (conditionSet K)) (tau : ZFSet)
      (hNu : SetUniverse.mk (SetForcing.niceRealName (forcingCCC K) (cohenTop K) p tau) ∈ expandedMembershipReduct T),
      HasNiceShape (⊤ : Condition (collapseElement e ⟨⟨K⟩,hI⟩))
        (collapseElement e ⟨⟨SetForcing.niceRealName (forcingCCC K) (cohenTop K) p tau⟩,hNu⟩) := by
  let f := SetForcing.candidateTripleGroundFunctions p0 extra
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := conditionSet K)) f
  dsimp only
  intro T e hn hI p tau hNu
  let I : expandedMembershipReduct T := ⟨⟨K⟩,hI⟩
  let Nu : expandedMembershipReduct T :=
    ⟨⟨SetForcing.niceRealName (forcingCCC K) (cohenTop K) p tau⟩,hNu⟩
  let Top : expandedMembershipReduct T := ⟨finiteOrdinal 0,hn 0⟩
  obtain ⟨hcheck,huncheck⟩ := canonicalCounting_check_closure p0 extra T
  have hTop : Top.val.value = code (⊤ : Condition I.val.value) :=
    finiteOrdinal_zero_value.trans (code_top_eq_empty K).symm
  have hNativeTop : code (⊤ : Condition (collapseElement e I)) = collapseElement e Top := by
    rw [code_top_eq_empty,show collapseElement e Top = (finiteOrdinal 0).value from
      collapseElement_numeral e hn 0,finiteOrdinal_zero_value]
  apply hasNiceShape_collapse e hn hcheck huncheck I Nu Top ⊤ hTop ⊤ hNativeTop
  have hShape := niceRealName_hasNiceShape K (cohenTop K) p tau
  have ht : (orderEquiv K).symm (cohenTop K) = ⊤ := (orderEquiv K).symm_apply_apply ⊤
  rw [ht] at hShape
  exact hShape

end TuringJump.Models.IndexedCohen.Coding
