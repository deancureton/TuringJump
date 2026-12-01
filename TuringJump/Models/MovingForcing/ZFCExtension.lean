module

public import TuringJump.Models.MovingForcing.Ground
public import TuringJump.Models.MovingForcing.ChoiceNameClosure
public import TuringJump.Models.MovingForcing.ReplacementCandidates
public import TuringJump.Models.SetForcing.ZFCExtension

/-! Full original ZFC in extensions of an actually reflected moving-poset
ground. The countable old context is fixed; the original poset is unrestricted. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem movingZfcGround_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet) (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (conditionIndex : (n : ℕ) → CodedCohen.Formula (n+1) → ℕ)
    (hCondition : ∀ n (φ : CodedCohen.Formula (n+1)) a b,
      f (conditionIndex n φ) a b = forcingWitnessConditionFunctions (P := P)
        (Encodable.encode (⟨n+1,φ⟩ : Σ n, CodedCohen.Formula n)) a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (A : ZFSet) (_hAt : A.IsTransitive)
      (_hOld : ∀ x ∈ A, SetUniverse.mk x ∈ expandedMembershipReduct T)
      (_hAS : SetUniverse.mk A ∈ expandedMembershipReduct T)
      (_hn : ∀ n, finiteOrdinal n ∈ expandedMembershipReduct T)
      (_hw : omega ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hBase : ∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (logicalHullFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T)
      (_hZfc : ∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (zfcNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      FixedLogicalGroundProperties (P := collapseElement e Pcode) (transitiveModelSet e) A ∧
      ∀ F : Order.PFilter (CodedCondition (collapseElement e Pcode)),
        (∀ D ∈ transitiveModelSet e, CodedDense (collapseElement e Pcode) D → ∃ q ∈ F, q.val ∈ D) →
        AtomicTruth (transitiveModelSet e) F ∧ LogicalTruth (transitiveModelSet e) F ∧
        (membershipSetStructure (codedExtension (transitiveModelSet e)
          {q | q ∈ genericFilterSet (collapseElement e Pcode) F}) ⊨ membershipTheory) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e A hAt hOld hAS hn hw hPS hOS hBase hZfc
  have hFull (k) (a b : expandedMembershipReduct T) : SetUniverse.mk
      (fullNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [zfcNameFunctions_even] using hZfc (2*k) a b
  have hAx (k) (a b : expandedMembershipReduct T) : SetUniverse.mk
      (axiomNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [fullNameFunctions_even] using hFull (2*k) a b
  have hRange (k) (a b : expandedMembershipReduct T) : SetUniverse.mk
      (rangeNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [fullNameFunctions_range] using hFull (4*k+3) a b
  have hRep (k) (a b : expandedMembershipReduct T) : SetUniverse.mk
      (replacementNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [fullNameFunctions_witness] using hFull (4*k+1) a b
  have hChoice (k) (a b : expandedMembershipReduct T) : SetUniverse.mk
      (CodedCohen.choiceNameFunctions k a.val.value b.val.value) ∈ expandedMembershipReduct T := by
    simpa only [zfcNameFunctions_odd] using hZfc (2*k+1) a b
  have hprops := movingLogicalGroundProperties_of_hull f hfPair T e A hAt hOld hAS hn hw hPS hOS hBase
  obtain ⟨hsep,hpow,hrange,hOrdinal,hGraph⟩ := choiceNameClosure_moving_of_hull f hfPair
    T e hn hPS hOS (hBase 1) (hBase 2) hAx hRange hChoice
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  refine ⟨hprops,?_⟩
  intro F hg
  have hcopy := hprops
  obtain ⟨_,ht,_,_,_,_,_,_,_,_,hD,hW,hLD,hLW⟩ := hcopy
  obtain ⟨hAtomic,hLogical⟩ := logical_truth_of_model_generic _ ht hD hW hLD hLW F hg
  have hCover : ReplacementCandidateCoverage (transitiveModelSet e) F := @replacementCandidateCoverage_of_moving_hull_closed P _ f hfPair conditionIndex hCondition
    T e hn hPS hOS hRep F hg hLogical
  exact ⟨hAtomic,hLogical,codedExtension_model_membershipTheory_of_choice_ground _ hprops
    hsep hpow hrange hOrdinal hGraph F hLogical hCover⟩

/-- Concrete original full-name operators plus the actual selected-condition symbols. -/
noncomputable def movingZfcNameFunctions (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then zfcNameFunctions (P := P) (k/2)
  else forcingWitnessConditionFunctions (P := P) (k/2)

@[simp] theorem movingZfcNameFunctions_even (k : ℕ) :
    movingZfcNameFunctions (P := P) (2*k) = zfcNameFunctions (P := P) k := by
  simp [movingZfcNameFunctions]

@[simp] theorem movingZfcNameFunctions_odd (k : ℕ) :
    movingZfcNameFunctions (P := P) (2*k+1) = forcingWitnessConditionFunctions (P := P) k := by
  simp [movingZfcNameFunctions,Nat.add_div]

noncomputable def movingZfcExtraFunctions (extra : ℕ → ZFSet → ZFSet → ZFSet)
    (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then movingZfcNameFunctions (P := P) (k/2) else extra (k/2)


@[simp] theorem movingZfcExtraFunctions_odd (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) :
    movingZfcExtraFunctions (P := P) extra (2*k+1) = extra k := by
  simp [movingZfcExtraFunctions,Nat.add_div]

noncomputable def movingZfcHullFunctions (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    ℕ → ZFSet → ZFSet → ZFSet := operatorHullFunctions (P := P) (movingZfcExtraFunctions (P := P) extra)


end TuringJump.Models.SetForcing
