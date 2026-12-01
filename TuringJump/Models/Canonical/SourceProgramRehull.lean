module

public import TuringJump.Models.Canonical.SourceProgramGround

/-! Actual later canonical grounds retaining original source syntax and an arbitrary new real. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing IndexedCohen.Coding

/-- Countably many verbatim old source objects plus independently specified objects.
The latter include any original ordinal tuple not known to belong to the old hull. -/
noncomputable def sourceProgramRehullParameters
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Y : Set ℕ) (objects : ℕ → ZFSet) (params : Set ZFSet) : Set ZFSet :=
  insert (realSet Y) (insert (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet Y))
    (params ∪ (Set.range fun n => (e n).val.value) ∪ Set.range objects))

theorem sourceProgramRehullParameters_countable
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Y : Set ℕ) (objects : ℕ → ZFSet) (params : Set ZFSet) (hp : params.Countable) :
    (sourceProgramRehullParameters e Y objects params).Countable :=
  (((hp.union (Set.countable_range _)).union (Set.countable_range _)).insert _).insert _

/-- Every fixed original source object is retained verbatim, as are arbitrary
explicitly listed ordinals, names, conditions and index graphs. -/
theorem retained_of_sourceProgramRehullParameters
    {S Snew : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Y : Set ℕ) (objects : ℕ → ZFSet) (params : Set ZFSet)
    (h : ∀ x ∈ sourceProgramRehullParameters e Y objects params, SetUniverse.mk x ∈ Snew) :
    (∀ x : S, SetUniverse.mk x.val.value ∈ Snew) ∧
    (∀ n, SetUniverse.mk (objects n) ∈ Snew) ∧
    (∀ x ∈ params, SetUniverse.mk x ∈ Snew) ∧
    SetUniverse.mk (realSet Y) ∈ Snew ∧
    SetUniverse.mk (SetDegreeObjects.degreeObject (ClassicalDegree.ofSet Y)) ∈ Snew := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply h
    simp only [sourceProgramRehullParameters, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
    exact Or.inr (Or.inr (Or.inl (Or.inr ⟨e.symm x, by simp⟩)))
  · intro n
    apply h
    simp only [sourceProgramRehullParameters, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
    exact Or.inr (Or.inr (Or.inr ⟨n,rfl⟩))
  · intro x hx
    apply h
    simp only [sourceProgramRehullParameters, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
    exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
  · exact h _ (Set.mem_insert _ _)
  · exact h _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))


/-- Construct a genuinely new suitable ground after the original program selection.
No membership of Y in the original hull and no generic/map/program realization
is assumed. The complete counting constructor outcome is preserved below. -/
theorem exists_canonical_source_program_rehull (p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase)))
    (pi : ClassicalDegree ≃o ClassicalDegree) (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (oldS : membershipLanguage.ElementarySubstructure SetUniverse)
    (oldEnum : ℕ ≃ oldS) (Y : Set ℕ) (objects : ℕ → ZFSet)
    (params : Set ZFSet) (hp : params.Countable) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := (conditionSet (columnIndexSet realColumnBase))))
      (candidateTripleGroundFunctions p0 (realDefinitionFunctions (P := (conditionSet (columnIndexSet realColumnBase))) (freshColumnGroundFunctions (halfColumnHullFunctions realColumnBase extra))))
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T,
    ∃ hPS : SetUniverse.mk (conditionSet (columnIndexSet realColumnBase)) ∈ expandedMembershipReduct T,
    ∃ CountK Q : expandedMembershipReduct T,
    ∃ hpS : SetUniverse.mk p0.val ∈ expandedMembershipReduct T,
    ∃ hQ : Q.val.value = CodedCollapse.collapseConditionSet CountK.val.value,
    ∃ hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T,
    ∃ _hw : omega ∈ expandedMembershipReduct T,
    ∃ _hOS : SetUniverse.mk (forcingOrderTable (P := (conditionSet (columnIndexSet realColumnBase)))) ∈ expandedMembershipReduct T,
    ∃ RealK R Seed D H : expandedMembershipReduct T,
      CountK.val.value = ZFSet.powerset (internalRealNameBound p0) ∧
      RealK.val.value = candidateRealNames p0 ∧
      R.val.value = realCollectionName p0 (candidateRealNames p0) ∧
      Seed.val.value = codedRealSeedName p0.val R.val.value ∧
      D.val.value = SetDegreeObjects.allDegreeObjects ∧
      H.val.value = GlobalDegreeExtension.globalGraph pi ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ x ∈ sourceProgramRehullParameters oldEnum Y objects params,
        SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      SetUniverse.mk realColumnBase ∈ expandedMembershipReduct T ∧
      SetUniverse.mk (columnIndexSet realColumnBase) ∈ expandedMembershipReduct T ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      (∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (halfColumnHullFunctions realColumnBase extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      SourceFreshColumnHullRealization (expandedMembershipReduct T) ∧
      let Pc : expandedMembershipReduct T := ⟨⟨(conditionSet (columnIndexSet realColumnBase))⟩,hPS⟩
      letI := movingConditionPreorder e Pc
      letI := collapsePreorderOfEq CountK.val.value Q.val.value hQ
      letI := movingConditionPreorder e Q
      let p := movingConditionEquiv e Pc ⟨p0,hpS⟩
      let q := movingConditionEquiv e Q (hullCollapseEmptyCondition hn CountK Q hQ)
      FixedLogicalGroundProperties (P := collapseElement e Pc) (transitiveModelSet e) A ∧
      (∀ nu, nu ∈ collapseElement e RealK ↔ nu ∈ transitiveModelSet e ∧
        nu ⊆ ZFSet.prod (checkedNumeralNames p) (collapseElement e Pc)) ∧
      collapseElement e R = realCollectionName p (collapseElement e RealK) ∧
      collapseElement e Seed = codedRealSeedName p.val (collapseElement e R) ∧
      ∃ eQ : CodedCondition (collapseElement e Q) ≃o
          CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e CountK)),
        (∀ r, (eQ r).val = r.val) ∧ eQ q = CodedCollapse.wordEquiv (collapseElement e CountK) [] ∧
        CandidateCountingTripleOutcome (transitiveModelSet e) (collapseElement e CountK) p q eQ ∧
        ∃ I : Order.Ideal ClassicalDegree, ∃ hI : (I : Set ClassicalDegree).Countable,
          ∃ rho : I ≃o I,
            (∀ d, d ∈ I ↔ SetUniverse.mk (SetDegreeObjects.degreeObject d) ∈ expandedMembershipReduct T) ∧
            (∀ a : I, (rho a).val = pi a.val) ∧
            collapseElement e H = canonicalDegreeMapGraph hI rho ∧ ClassicalDegree.Persistent rho ∧
            ∀ F : Order.PFilter (CodedCondition (ZFSet.prod
                (ZFSet.prod (collapseElement e Pc) (collapseElement e Q)) (collapseElement e Q))),
              productCondition (productCondition p q) q ∈ F →
              (∀ E ∈ transitiveModelSet e, CodedDense (ZFSet.prod
                  (ZFSet.prod (collapseElement e Pc) (collapseElement e Q)) (collapseElement e Q)) E →
                ∃ r ∈ F, r.val ∈ E) →
              let G := {r | r ∈ genericFilterSet (collapseElement e Pc) (leftFilter (leftFilter F))}
              CanonicalFirstNameSemantics (transitiveModelSet e) G p (collapseElement e R) (collapseElement e Seed) ∧
              PersistentWholeNativePiExtensionAt (codedExtension (transitiveModelSet e) G) I pi := by
  exact exists_canonicalCounting_freshColumn_ground p0 pi
    (halfColumnHullFunctions realColumnBase extra) A hAc hAt
    (sourceProgramRehullParameters oldEnum Y objects params)
    (sourceProgramRehullParameters_countable oldEnum Y objects params hp)

end TuringJump.Models.DefinabilityName.CanonicalCollapse
