module

public import TuringJump.Models.Products.ProductNameLiftCollapse
public import TuringJump.Models.Collapse.MovingConditions

/-! Coordinate lifts with their actual moving top labels. -/
@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

theorem collapseElement_leftLiftName_moving
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (Q : S) (top : HullCondition S Q.val.value)
    (hLift : ∀ σ : S, SetUniverse.mk (leftLiftName top.val σ.val.value) ∈ S)
    (hUnlift : ∀ σ : S, SetUniverse.mk (leftUnliftName σ.val.value) ∈ S)
    (σ : S) :
    collapseElement e ⟨⟨leftLiftName top.val σ.val.value⟩,hLift σ⟩ =
      leftLiftName (movingConditionEquiv e Q top) (collapseElement e σ) := by
  apply collapseElement_relabelName_of_leftInverse e
    (fun p => ZFSet.pair p top.val.val)
    (fun p => (CodedCohen.decodeNamePair p).1)
    (fun p => ZFSet.pair p (movingConditionEquiv e Q top).val)
    (fun p => by simp only [CodedCohen.decodeNamePair_pair]) hLift hUnlift
    (fun p => elementary_pair_mem S p (hullConditionElement top))
  · intro p hp
    exact (elementary_pair_components_mem S p top.val.val hp).1
  · intro p
    exact collapseElement_pair e p (hullConditionElement top) _ rfl

theorem collapseElement_rightLiftName_moving
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P : S) (top : HullCondition S P.val.value)
    (hLift : ∀ σ : S, SetUniverse.mk (rightLiftName top.val σ.val.value) ∈ S)
    (hUnlift : ∀ σ : S, SetUniverse.mk (rightUnliftName σ.val.value) ∈ S)
    (σ : S) :
    collapseElement e ⟨⟨rightLiftName top.val σ.val.value⟩,hLift σ⟩ =
      rightLiftName (movingConditionEquiv e P top) (collapseElement e σ) := by
  apply collapseElement_relabelName_of_leftInverse e
    (fun p => ZFSet.pair top.val.val p)
    (fun p => (CodedCohen.decodeNamePair p).2)
    (fun p => ZFSet.pair (movingConditionEquiv e P top).val p)
    (fun p => by simp only [CodedCohen.decodeNamePair_pair]) hLift hUnlift
    (fun p => elementary_pair_mem S (hullConditionElement top) p)
  · intro p hp
    exact (elementary_pair_components_mem S top.val.val p hp).2
  · intro p
    exact collapseElement_pair e (hullConditionElement top) p _ rfl

end TuringJump.Models.SetForcing
