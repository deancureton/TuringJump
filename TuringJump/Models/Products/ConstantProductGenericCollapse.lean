module

public import TuringJump.Models.Products.ConstantProductGeneric
public import TuringJump.Models.SetForcing.ForcedPartCollapse
public import TuringJump.Models.Moving.ProductForcing

/-! Concrete cross-decision and selected-witness operators for moving grounds. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {P Q : ZFSet.{0}} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

omit [Preorder (CodedCondition Q)] in
@[simp] theorem constantCrossPositive_pair (top : CodedCondition P) (τ : ZFSet)
    (p : CodedCondition P) (q : CodedCondition Q) :
    ConstantCrossPositive top τ (productCondition p q) ↔
      ForcesMem p (codedCheck top.val q.val) τ := by
  unfold ConstantCrossPositive
  rw [productConditionEquiv_productCondition]

/-- A total original operator selecting a positive stronger pair when one
exists. A malformed descriptor or absent witness returns the empty set. -/
noncomputable def constantCrossWitness (top : CodedCondition P) (τ a : ZFSet) : ZFSet :=
  if ha : a ∈ ZFSet.prod P Q then
    if h : ∃ s : CodedCondition (ZFSet.prod P Q), s ≤ ⟨a,ha⟩ ∧ ConstantCrossPositive top τ s
    then h.choose.val else ∅
  else ∅

/-- The actual finite family retained before taking the membership collapse. -/
noncomputable def constantCrossFunctions (top : CodedCondition P) :
    ℕ → ZFSet → ZFSet → ZFSet
  | 0 => fun τ _ => constantCrossDense (Q := Q) top τ
  | 1 => constantCrossWitness (Q := Q) top
  | _+2 => fun _ _ => ∅

theorem constantCrossWitness_spec (top : CodedCondition P) (τ : ZFSet)
    (r : CodedCondition (ZFSet.prod P Q))
    (h : ∃ s : CodedCondition (ZFSet.prod P Q), s ≤ r ∧ ConstantCrossPositive top τ s) :
    ∃ s : CodedCondition (ZFSet.prod P Q),
      constantCrossWitness (Q := Q) top τ r.val = s.val ∧ s ≤ r ∧ ConstantCrossPositive top τ s := by
  classical
  simp only [constantCrossWitness,dite_eq_left r.mem]
  split
  next he => exact ⟨he.choose,rfl,he.choose_spec⟩
  next he => exact (he h).elim

/-- Actual selected witnesses restrict the existential to the retained original
conditions. This is the negative-branch justification, not a density assumption. -/
theorem constantCross_exists_hull_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (top : CodedCondition P) (τ : S)
    (hw : ∀ a b : S, SetUniverse.mk (constantCrossWitness (Q := Q) top a.val.value b.val.value) ∈ S)
    (r : HullCondition S (ZFSet.prod P Q)) :
    (∃ s : CodedCondition (ZFSet.prod P Q), s ≤ r.val ∧ ConstantCrossPositive top τ.val.value s) ↔
    ∃ s : HullCondition S (ZFSet.prod P Q), s ≤ r ∧ ConstantCrossPositive top τ.val.value s.val := by
  constructor
  · intro h
    obtain ⟨s,he,hs,hpos⟩ := constantCrossWitness_spec top τ.val.value r.val h
    have hmem : SetUniverse.mk s.val ∈ S := he ▸ hw τ (hullConditionElement r)
    exact ⟨⟨s,hmem⟩,hs,hpos⟩
  · rintro ⟨s,hs,hpos⟩
    exact ⟨s.val,hs,hpos⟩

/-- Exact positive-branch transport, on every raw name and retained pair. -/
theorem expansion_constantCrossPositive_moving
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p σ τ, R 0 p σ τ ↔ atomicClausePredicates (P := P.val.value) 0 p σ τ)
      (_h1 : ∀ p σ τ, R 1 p σ τ ↔ atomicClausePredicates (P := P.val.value) 1 p σ τ)
      (_hcheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (top p : HullCondition (expandedMembershipReduct T) P.val.value)
      (q : HullCondition (expandedMembershipReduct T) Q.val.value) (τ : expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      ConstantCrossPositive top.val τ.val.value (productCondition p.val q.val) ↔
        ConstantCrossPositive (movingConditionEquiv e P top) (collapseElement e τ)
          (productCondition (movingConditionEquiv e P p) (movingConditionEquiv e Q q)) := by
  let := membershipExpansionStructure R f
  intro T e P O Q instP instQ hO h0 h1 hcheck huncheck top p q τ
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  rw [constantCrossPositive_pair,constantCrossPositive_pair]
  let checkQ : expandedMembershipReduct T :=
    ⟨⟨codedCheck top.val.val q.val.val⟩,hcheck (hullConditionElement top) (hullConditionElement q)⟩
  have h := (expansion_atomicForcing_moving_collapse R f T e P O hO h0 h1 checkQ τ p).1
  have hc : collapseElement e checkQ = codedCheck
      (collapseElement e (hullConditionElement top)) (collapseElement e (hullConditionElement q)) :=
    collapseElement_check e hcheck huncheck (hullConditionElement top) (hullConditionElement q)
  rw [hc] at h
  exact h

/-- The complete cross operator commutes with moving collapse. In particular,
its permanent-negative branch quantifies over all native stronger pairs. -/
theorem expansion_constantCrossDense_moving
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p σ τ, R 0 p σ τ ↔ atomicClausePredicates (P := P.val.value) 0 p σ τ)
      (_h1 : ∀ p σ τ, R 1 p σ τ ↔ atomicClausePredicates (P := P.val.value) 1 p σ τ)
      (_hcheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (top : HullCondition (expandedMembershipReduct T) P.val.value)
      (_hw : ∀ a b : expandedMembershipReduct T, SetUniverse.mk
        (constantCrossWitness (Q := Q.val.value) top.val a.val.value b.val.value) ∈ expandedMembershipReduct T)
      (τ W : expandedMembershipReduct T)
      (_hW : W.val.value = constantCrossDense (Q := Q.val.value) top.val τ.val.value),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      collapseElement e W = constantCrossDense (Q := collapseElement e Q)
        (movingConditionEquiv e P top) (collapseElement e τ) := by
  let := membershipExpansionStructure R f
  intro T e P O Q instP instQ hO h0 h1 hcheck huncheck top hw τ W hW
  let S := expandedMembershipReduct T
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  let L := (hullProductOrderIso S P.val.value Q.val.value).trans
    { Equiv.prodCongr (movingConditionEquiv e P) (movingConditionEquiv e Q) with
      map_rel_iff' := by
        intro a b
        exact and_congr (movingCondition_le_iff e P a.1 b.1)
          (movingCondition_le_iff e Q a.2 b.2) }
  let E : HullCondition S (ZFSet.prod P.val.value Q.val.value) ≃o
      CodedCondition (ZFSet.prod (collapseElement e P) (collapseElement e Q)) :=
    L.trans { (productConditionEquiv _ _).symm with
      map_rel_iff' := by intro a b; exact productCondition_le_iff _ _ _ _ }
  have hpair (p : HullCondition S P.val.value) (q : HullCondition S Q.val.value) :
      E (hullProductCondition p q) =
        productCondition (movingConditionEquiv e P p) (movingConditionEquiv e Q q) := by
    change productCondition
      (movingConditionEquiv e P (hullProductEquiv S P.val.value Q.val.value (hullProductCondition p q)).1)
      (movingConditionEquiv e Q (hullProductEquiv S P.val.value Q.val.value (hullProductCondition p q)).2) = _
    rw [hullProductEquiv_pair]
  have hpos (r : HullCondition S (ZFSet.prod P.val.value Q.val.value)) :
      ConstantCrossPositive top.val τ.val.value r.val ↔
        ConstantCrossPositive (movingConditionEquiv e P top) (collapseElement e τ) (E r) := by
    obtain ⟨⟨p,q⟩,rfl⟩ := (hullProductEquiv S P.val.value Q.val.value).symm.surjective r
    change ConstantCrossPositive top.val τ.val.value (productCondition p.val q.val) ↔
      ConstantCrossPositive (movingConditionEquiv e P top) (collapseElement e τ) (E (hullProductCondition p q))
    rw [hpair]
    exact expansion_constantCrossPositive_moving R f T e P O Q hO h0 h1 hcheck huncheck top p q τ
  have hex (r : HullCondition S (ZFSet.prod P.val.value Q.val.value)) :
      (∃ s : CodedCondition (ZFSet.prod P.val.value Q.val.value),
        s ≤ r.val ∧ ConstantCrossPositive top.val τ.val.value s) ↔
      ∃ s : CodedCondition (ZFSet.prod (collapseElement e P) (collapseElement e Q)),
        s ≤ E r ∧ ConstantCrossPositive (movingConditionEquiv e P top) (collapseElement e τ) s := by
    rw [constantCross_exists_hull_iff top.val τ hw r]
    constructor
    · rintro ⟨s,hs,hp⟩
      exact ⟨E s,E.monotone hs,(hpos s).mp hp⟩
    · rintro ⟨s,hs,hp⟩
      exact ⟨E.symm s,by simpa only [E.symm_apply_apply] using E.symm.monotone hs,(hpos _).mpr (by simpa using hp)⟩
  have hmem (r : HullCondition S (ZFSet.prod P.val.value Q.val.value)) :
      r.val.val ∈ W.val.value ↔ (E r).val ∈ constantCrossDense (Q := collapseElement e Q)
        (movingConditionEquiv e P top) (collapseElement e τ) := by
    rw [hW,mem_constantCrossDense,mem_constantCrossDense,hpos r,hex r]
  have hval (r : HullCondition S (ZFSet.prod P.val.value Q.val.value)) :
      collapseElement e (hullConditionElement r) = (E r).val := by
    obtain ⟨⟨p,q⟩,rfl⟩ := (hullProductEquiv S P.val.value Q.val.value).symm.surjective r
    change collapseElement e (hullConditionElement (hullProductCondition p q)) = (E (hullProductCondition p q)).val
    rw [hpair]
    exact collapseElement_pair e (hullConditionElement p) (hullConditionElement q)
      (hullConditionElement (hullProductCondition p q)) rfl
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := (mem_collapseElement e W z).mp hz
    have hxprod : x.val.value ∈ ZFSet.prod P.val.value Q.val.value := by
      rw [hW,constantCrossDense,ZFSet.mem_sep] at hx
      exact hx.1
    let r : HullCondition S (ZFSet.prod P.val.value Q.val.value) := ⟨⟨x.val.value,hxprod⟩,x.property⟩
    change collapseElement e (hullConditionElement r) ∈ _
    rw [hval r]
    exact (hmem r).mp hx
  · intro hz
    have hzprod : z ∈ ZFSet.prod (collapseElement e P) (collapseElement e Q) := by
      rw [constantCrossDense,ZFSet.mem_sep] at hz
      exact hz.1
    let r := E.symm ⟨z,hzprod⟩
    apply (mem_collapseElement e W z).mpr
    refine ⟨hullConditionElement r,(hmem r).mpr ?_,?_⟩
    · simpa only [r,E.apply_symm_apply] using hz
    · simpa only [r,E.apply_symm_apply] using hval r

/-- The concrete two-operator family realizes cross membership for every native
raw name in the very same collapsed ground. -/
theorem constantCrossDense_mem_of_hull_closed
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T) (P O Q : expandedMembershipReduct T)
      [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
      (_hO : O.val.value = forcingOrderTable (P := P.val.value))
      (_h0 : ∀ p σ τ, R 0 p σ τ ↔ atomicClausePredicates (P := P.val.value) 0 p σ τ)
      (_h1 : ∀ p σ τ, R 1 p σ τ ↔ atomicClausePredicates (P := P.val.value) 1 p σ τ)
      (_hcheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedCheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (_huncheck : ∀ t x : expandedMembershipReduct T,
        SetUniverse.mk (codedUncheck t.val.value x.val.value) ∈ expandedMembershipReduct T)
      (top : HullCondition (expandedMembershipReduct T) P.val.value)
      (_hextra : ∀ k (a b : expandedMembershipReduct T), SetUniverse.mk
        (constantCrossFunctions (Q := Q.val.value) top.val k a.val.value b.val.value) ∈ expandedMembershipReduct T),
      letI := movingConditionPreorder e P
      letI := movingConditionPreorder e Q
      ∀ τ ∈ transitiveModelSet e, constantCrossDense (Q := collapseElement e Q)
        (movingConditionEquiv e P top) τ ∈ transitiveModelSet e := by
  let := membershipExpansionStructure R f
  intro T e P O Q instP instQ hO h0 h1 hcheck huncheck top hextra
  let := movingConditionPreorder e P
  let := movingConditionPreorder e Q
  intro τ hτ
  obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hτ
  let W : expandedMembershipReduct T :=
    ⟨⟨constantCrossDense (Q := Q.val.value) top.val (e i).val.value⟩,hextra 0 (e i) (e i)⟩
  have he := expansion_constantCrossDense_moving R f T e P O Q hO h0 h1
    hcheck huncheck top (fun a b => hextra 1 a b) (e i) W rfl
  have hi' : collapseElement e (e i) = τ := by
    simpa only [collapseElement,modelCollapse,e.symm_apply_apply] using hi
  rw [hi'] at he
  rw [← he]
  exact (mem_collapseRange _ _).mpr ⟨e.symm W,rfl⟩

end TuringJump.Models.SetForcing
