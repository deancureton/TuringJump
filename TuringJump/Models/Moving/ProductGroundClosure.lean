module

public import TuringJump.Models.Moving.ProductNameLift
public import TuringJump.Models.Moving.ProductForcing
public import TuringJump.Models.SetForcing.ForcedPartCollapse

/-! Concrete original product operators retained in one common moving hull.
The functions, inverse lifts and bounded forcing parts are constructed before
collapse. Native closure follows from exact moving collapse identities. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Finite original product operations, as an actual countable binary family.
The existing common ground retains extra index k at global index 2*k+1. -/
noncomputable def movingProductExtraFunctions (topP : CodedCondition P)
    (topQ : CodedCondition Q) : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => fun σ _ => leftLiftName topQ σ
  | 1 => fun σ _ => leftUnliftName σ
  | 2 => fun σ _ => rightLiftName topP σ
  | 3 => fun σ _ => rightUnliftName σ
  | 4 => forcedNamePartFunction topP
  | 5 => forcedNamePartFunction topQ
  | 6 => forcedNamePartFunction (productCondition topP topQ)
  | _+7 => fun _ _ => ∅


/-- The concrete original lift and inverse operations realize both native
coordinate name-lift closures on the same original membership collapse. -/
theorem movingProduct_nameLifts_mem_of_hull_closed
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
    (topP : HullCondition S P.val.value) (topQ : HullCondition S Q.val.value)
    (hExtra : ∀ k (a b : S), SetUniverse.mk
      (movingProductExtraFunctions topP.val topQ.val k a.val.value b.val.value) ∈ S) :
    ∀ σ ∈ transitiveModelSet e,
      leftLiftName (movingConditionEquiv e Q topQ) σ ∈ transitiveModelSet e ∧
      rightLiftName (movingConditionEquiv e P topP) σ ∈ transitiveModelSet e := by
  have hleft (σ : S) : SetUniverse.mk (leftLiftName topQ.val σ.val.value) ∈ S :=
    hExtra 0 σ σ
  have hleftInv (σ : S) : SetUniverse.mk (leftUnliftName σ.val.value) ∈ S :=
    hExtra 1 σ σ
  have hright (σ : S) : SetUniverse.mk (rightLiftName topP.val σ.val.value) ∈ S :=
    hExtra 2 σ σ
  have hrightInv (σ : S) : SetUniverse.mk (rightUnliftName σ.val.value) ∈ S :=
    hExtra 3 σ σ
  intro σ hσ
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hσ
  have hi' : collapseElement e (e i) = σ := by
    simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi
  constructor
  · let X : S := ⟨⟨leftLiftName topQ.val (e i).val.value⟩,hleft (e i)⟩
    have h : collapseElement e X ∈ transitiveModelSet e :=
      (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
    have he := collapseElement_leftLiftName_moving e Q topQ hleft hleftInv (e i)
    change collapseElement e X = _ at he
    rw [← hi',← he]
    exact h
  · let X : S := ⟨⟨rightLiftName topP.val (e i).val.value⟩,hright (e i)⟩
    have h : collapseElement e X ∈ transitiveModelSet e :=
      (mem_collapseRange _ _).mpr ⟨e.symm X,rfl⟩
    have he := collapseElement_rightLiftName_moving e P topP hright hrightInv (e i)
    change collapseElement e X = _ at he
    rw [← hi',← he]
    exact h

/-- Original extra index4 realizes every native bounded forcing part in the
first factor, in that factor's actual richer predicate interpretation. -/
theorem movingProduct_leftPart_mem_of_hull_closed
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop) (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)]
      (Q : ZFSet) [Preorder (CodedCondition Q)]
      (topP : HullCondition (expandedMembershipReduct T) P.val.value) (topQ : CodedCondition Q)
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p σ τ, R 0 p σ τ ↔ atomicClausePredicates (P := P.val.value) 0 p σ τ)
      (_h1 : ∀ p σ τ, R 1 p σ τ ↔ atomicClausePredicates (P := P.val.value) 1 p σ τ)
      (_hcheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ top x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck top.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_hExtra : ∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (movingProductExtraFunctions topP.val topQ k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      ∀ (p : CodedCondition (collapseElement e P)) (σ D : ZFSet),
        σ ∈ transitiveModelSet e → D ∈ transitiveModelSet e →
          forcedNamePart (movingConditionEquiv e P topP) p σ D ∈ transitiveModelSet e := by
  let := membershipExpansionStructure R f
  intro T e P O instP Q instQ topP topQ hO h0 h1 hcheck huncheck hExtra
  exact forcedNamePart_mem_of_hull_closed R f T e P O hO h0 h1 hcheck huncheck topP
    (fun a D => hExtra 4 a D)


end TuringJump.Models.SetForcing
