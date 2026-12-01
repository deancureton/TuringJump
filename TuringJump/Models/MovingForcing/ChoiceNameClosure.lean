module

public import TuringJump.Models.MovingForcing.AxiomNameCollapse
public import TuringJump.Models.MovingForcing.ReplacementNameCollapse
public import TuringJump.Models.Cohen.ChoiceGround

/-! All native ZFC name closures for the same actual moved-poset ground.
Ordinal covers and valuation graphs reuse their forcing-independent proofs.
No candidate coverage or desired native model property is assumed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- Original concrete operators realize native Separation/Power Set/range
names, actual ordinal covers, and actual valuation-graph names simultaneously. -/
theorem choiceNameClosure_moving_of_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (_hcheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_hAx : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (axiomNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T)
      (_hRange : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (rangeNameFunctions (P := P) k a.val.value b.val.value) ∈ expandedMembershipReduct T)
      (_hChoice : ∀ k (a b : expandedMembershipReduct T),
        SetUniverse.mk (CodedCohen.choiceNameFunctions k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      (∀ {n} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet),
        (∀ i, v i ∈ transitiveModelSet e) → ∀ sigma ∈ transitiveModelSet e,
          separationName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            phi v sigma ∈ transitiveModelSet e) ∧
      (∀ C ∈ transitiveModelSet e, ∀ sigma ∈ transitiveModelSet e,
        powersetName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
          C sigma ∈ transitiveModelSet e) ∧
      (∀ {n} (phi : CodedCohen.Formula (n+2)) (v : Fin n → ZFSet),
        (∀ i, v i ∈ transitiveModelSet e) → ∀ sigma ∈ transitiveModelSet e,
        ∀ C ∈ transitiveModelSet e,
          replacementRangeName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
            phi v sigma C ∈ transitiveModelSet e) ∧
      CodedCohen.OrdinalGroundCover (transitiveModelSet e) ∧
      (∀ top ∈ transitiveModelSet e, ∀ B ∈ transitiveModelSet e,
        valuationGraphName top B ∈ transitiveModelSet e) := by
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS hcheck huncheck hAx hRange hChoice
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  obtain ⟨hsep,hpow⟩ := axiomNameClosure_moving_of_hull f hfPair T e hn hPS hOS hAx
  have hrange : ∀ {n} (phi : CodedCohen.Formula (n+2)) (v : Fin n → ZFSet),
      (∀ i, v i ∈ transitiveModelSet e) → ∀ sigma ∈ transitiveModelSet e,
      ∀ C ∈ transitiveModelSet e,
        replacementRangeName (P := collapseElement e Pcode) {x | x ∈ transitiveModelSet e}
          phi v sigma C ∈ transitiveModelSet e := by
    intro n phi v hv sigma hsigma C hC
    exact replacementNameClosure_moving_of_hull f hfPair T e hn hPS hOS hRange
      phi v hv sigma hsigma C hC
  let d : S := ⟨finiteOrdinal 0,hn 0⟩
  have hOrdinal := CodedCohen.ordinalGroundCover_of_hull e
    (fun B => hChoice 0 B d) (fun B => hChoice 1 B d)
  have hValuation := valuationGraphName_mem_of_hull_closed e hcheck huncheck
    (fun top B => hChoice 2 top B) (fun top x => hChoice 3 top x)
  exact ⟨hsep,hpow,hrange,hOrdinal,hValuation⟩

end TuringJump.Models.SetForcing
