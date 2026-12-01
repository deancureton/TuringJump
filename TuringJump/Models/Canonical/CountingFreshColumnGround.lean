module

public import TuringJump.Models.Canonical.CountingOuterGround
public import TuringJump.Models.IndexedCohen.FreshColumn

/-! Actual canonical counting grounds retaining a whole fresh source column.
The uncountability argument takes place in the original powerset of omega.
The same ground still supplies the externally persistent whole current map.
No transport of source support or column names through collapse is claimed. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing
open IndexedCohen.Coding

local instance : Uncountable realColumnBase := realColumnBase_uncountable
local notation "SourceP" => conditionSet (columnIndexSet realColumnBase)

/-- Retain the concrete source column operators and arbitrary user extras. -/
noncomputable def freshColumnGroundFunctions (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) (a b : ZFSet) : ZFSet :=
  if (Nat.unpair k).1 = 0 then niceColumnFunctions realColumnBase (Nat.unpair k).2 a b
  else extra (Nat.unpair k).2 a b

@[simp] theorem freshColumnGroundFunctions_nice (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) (a b : ZFSet) :
    freshColumnGroundFunctions extra (Nat.pair 0 k) a b = niceColumnFunctions realColumnBase k a b := by
  simp [freshColumnGroundFunctions]

@[simp] theorem freshColumnGroundFunctions_extra (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) (a b : ZFSet) :
    freshColumnGroundFunctions extra (Nat.pair 1 k) a b = extra k a b := by
  simp [freshColumnGroundFunctions]

/-- The full source-hull consequence, uniformly in every condition and name.
The selected whole column avoids the actual nice name and condition support. -/
def SourceFreshColumnHullRealization
    (S : membershipLanguage.ElementarySubstructure SetUniverse) : Prop :=
  ∀ (p : HullCondition S SourceP) (tau : S),
    SetForcing.Forces Set.univ
      (CodedCohen.Formula.boundedAll 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc))
      ![tau.val.value,codedCheck (cohenTop (columnIndexSet realColumnBase)).val omega.value] p.val →
    let nu := niceColumnParameter realColumnBase p.val tau.val.value
    let alpha := niceFreshColumn realColumnBase p.val tau.val.value
    SetUniverse.mk nu ∈ S ∧ SetUniverse.mk alpha.val ∈ S ∧
      SetUniverse.mk (columnIndexGraph realColumnBase alpha) ∈ S ∧
      (∀ n : ℕ, SetUniverse.mk (columnEmbedding realColumnBase alpha n).val ∈ S) ∧
      SetForcing.ForcesEq p.val tau.val.value nu ∧
      (niceColumnSupport realColumnBase p.val tau.val.value).Countable ∧
      ∀ n : ℕ, columnEmbedding realColumnBase alpha n ∉ niceColumnSupport realColumnBase p.val tau.val.value

/-- Construct the same counting ground with concrete fresh-column closure.
All names/indices are selected before its generics; actual canonical semantics
and externally persistent current-map realization are preserved. The required
source operator closure is constructed, rather than assumed. -/
theorem exists_canonicalCounting_freshColumn_ground (p0 : CodedCondition SourceP)
    (pi : ClassicalDegree ≃o ClassicalDegree) (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (params : Set ZFSet) (hp : params.Countable) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := SourceP))
      (candidateTripleGroundFunctions p0 (realDefinitionFunctions (P := SourceP) (freshColumnGroundFunctions extra)))
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
    ∃ e : ℕ ≃ expandedMembershipReduct T,
    ∃ hPS : SetUniverse.mk SourceP ∈ expandedMembershipReduct T,
    ∃ CountK Q : expandedMembershipReduct T,
    ∃ hpS : SetUniverse.mk p0.val ∈ expandedMembershipReduct T,
    ∃ hQ : Q.val.value = CodedCollapse.collapseConditionSet CountK.val.value,
    ∃ hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T,
    ∃ _hw : omega ∈ expandedMembershipReduct T,
    ∃ _hOS : SetUniverse.mk (forcingOrderTable (P := SourceP)) ∈ expandedMembershipReduct T,
    ∃ RealK R Seed D H : expandedMembershipReduct T,
      CountK.val.value = ZFSet.powerset (internalRealNameBound p0) ∧
      RealK.val.value = candidateRealNames p0 ∧
      R.val.value = realCollectionName p0 (candidateRealNames p0) ∧
      Seed.val.value = codedRealSeedName p0.val R.val.value ∧
      D.val.value = SetDegreeObjects.allDegreeObjects ∧
      H.val.value = GlobalDegreeExtension.globalGraph pi ∧
      (∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      (∀ x ∈ params, SetUniverse.mk x ∈ expandedMembershipReduct T) ∧
      SetUniverse.mk realColumnBase ∈ expandedMembershipReduct T ∧
      SetUniverse.mk (columnIndexSet realColumnBase) ∈ expandedMembershipReduct T ∧
      canonicalArithmeticParameters ⊆ transitiveModelSet e ∧
      (∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (extra k a.val.value b.val.value) ∈ expandedMembershipReduct T) ∧
      SourceFreshColumnHullRealization (expandedMembershipReduct T) ∧
      let Pc : expandedMembershipReduct T := ⟨⟨SourceP⟩,hPS⟩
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
  classical
  obtain ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H,
      hCountK0,hRealK,hR,hSeed,hD,hH,hOld,hRetain,hAr,hOps,hRest⟩ :=
    exists_canonicalCounting_outer_ground p0 pi (freshColumnGroundFunctions extra) A hAc hAt
      (insert realColumnBase (insert (columnIndexSet realColumnBase) params)) ((hp.insert _).insert _)
  refine ⟨T,e,hPS,CountK,Q,hpS,hQ,hn,hw,hOS,RealK,R,Seed,D,H,
    hCountK0,hRealK,hR,hSeed,hD,hH,hOld,?_,?_,?_,hAr,?_,?_,hRest⟩
  · intro x hx
    exact hRetain x (Or.inr (Or.inr hx))
  · exact hRetain realColumnBase (Or.inl rfl)
  · exact hRetain (columnIndexSet realColumnBase) (Or.inr (Or.inl rfl))
  · intro k a b
    simpa only [freshColumnGroundFunctions_extra] using hOps (Nat.pair 1 k) a b
  · intro p tau hsub
    apply niceFreshColumn_hull_realization realColumnBase hn _ p tau hsub
    intro k a b
    simpa only [freshColumnGroundFunctions_nice] using hOps (Nat.pair 0 k) a b

end TuringJump.Models.DefinabilityName.CanonicalCollapse
