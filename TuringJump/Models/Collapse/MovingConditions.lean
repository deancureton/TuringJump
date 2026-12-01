module

public import TuringJump.Models.Collapse.NameEntries
public import TuringJump.Models.SetForcing.ClauseFormula

/-! Actual conditions and order codes moved through a countable membership
hull. Only original conditions belonging to the hull are restricted; neither
the original poset nor all its ambient conditions are assumed countable. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder

abbrev HullCondition (S : membershipLanguage.ElementarySubstructure SetUniverse) (P : ZFSet) :=
  {p : CodedCondition P // SetUniverse.mk p.val ∈ S}

/-- The original condition code as an actual original hull object. -/
def hullConditionElement {S : membershipLanguage.ElementarySubstructure SetUniverse}
    {P : ZFSet} (p : HullCondition S P) : S := ⟨⟨p.val.val⟩,p.property⟩

@[simp] theorem hullConditionElement_value
    {S : membershipLanguage.ElementarySubstructure SetUniverse} {P : ZFSet}
    (p : HullCondition S P) : (hullConditionElement p).val.value = p.val.val := rfl

/-- Every native collapsed condition comes from exactly one original hull
condition. Off-hull original conditions are not silently retained. -/
noncomputable def movingConditionEquiv
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S) :
    HullCondition S P.val.value ≃ CodedCondition (collapseElement e P) :=
  Equiv.ofBijective
    (fun p : HullCondition S P.val.value =>
      (⟨collapseElement e (hullConditionElement p),
        (collapseElement_mem_iff e (hullConditionElement p) P).mpr p.val.mem⟩ :
          CodedCondition (collapseElement e P))) (by
      constructor
      · intro p q hpq
        have he := collapseElement_injective e (congrArg CodedCondition.val hpq)
        apply Subtype.ext
        apply CodedCondition.ext
        exact congrArg (fun x : S => x.val.value) he
      · intro p
        obtain ⟨x,hx,he⟩ := (mem_collapseElement e P p.val).mp p.mem
        refine ⟨⟨⟨x.val.value,hx⟩,x.property⟩,?_⟩
        apply CodedCondition.ext
        exact he)

@[simp] theorem movingConditionEquiv_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    (p : HullCondition S P.val.value) :
    (movingConditionEquiv e P p).val = collapseElement e (hullConditionElement p) := rfl

@[simp] theorem movingConditionEquiv_symm_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    (p : CodedCondition (collapseElement e P)) :
    collapseElement e (hullConditionElement ((movingConditionEquiv e P).symm p)) = p.val :=
  congrArg CodedCondition.val ((movingConditionEquiv e P).apply_symm_apply p)

/-- The exact original restricted preorder, transported to the moved poset. -/
@[instance_reducible] noncomputable def movingConditionPreorder
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    [Preorder (CodedCondition P.val.value)] : Preorder (CodedCondition (collapseElement e P)) :=
  Preorder.lift (movingConditionEquiv e P).symm

/-- The actual condition equivalence is an order isomorphism for the moved
preorder. No equality with an independently supplied order is assumed. -/
noncomputable def movingConditionOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    [Preorder (CodedCondition P.val.value)] :
    letI := movingConditionPreorder e P
    HullCondition S P.val.value ≃o CodedCondition (collapseElement e P) := by
  let := movingConditionPreorder e P
  exact { movingConditionEquiv e P with
    map_rel_iff' := by
      intro p q
      change (movingConditionEquiv e P).symm (movingConditionEquiv e P p) ≤
        (movingConditionEquiv e P).symm (movingConditionEquiv e P q) ↔ p ≤ q
      simp only [Equiv.symm_apply_apply] }

theorem movingCondition_le_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    [Preorder (CodedCondition P.val.value)] (p q : HullCondition S P.val.value) :
    letI := movingConditionPreorder e P
    movingConditionEquiv e P p ≤ movingConditionEquiv e P q ↔ p.val ≤ q.val :=
  (movingConditionOrderIso e P).map_rel_iff

/-- Pair entries carry exactly the corresponding moved condition code. -/
theorem pair_movingCondition_mem_collapseElement_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    (σ τ : S) (p : HullCondition S P.val.value) :
    ZFSet.pair (collapseElement e σ) (movingConditionEquiv e P p).val ∈ collapseElement e τ ↔
      ZFSet.pair σ.val.value p.val.val ∈ τ.val.value :=
  pair_mem_collapseElement_iff e σ (hullConditionElement p) τ

/-- Every active native entry lifts to an original hull name, with exactly
the inverse original condition code; no off-hull label is introduced. -/
theorem pair_movingCondition_mem_collapseElement_lift
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P : S)
    (τ : S) {ρ : ZFSet} (p : CodedCondition (collapseElement e P))
    (h : ZFSet.pair ρ p.val ∈ collapseElement e τ) :
    ∃ σ : S, collapseElement e σ = ρ ∧
      ZFSet.pair σ.val.value ((movingConditionEquiv e P).symm p).val.val ∈ τ.val.value := by
  obtain ⟨σ,l,hσ,hl,hm⟩ := pair_mem_collapseElement_lift e τ h
  have hLabel : l = hullConditionElement ((movingConditionEquiv e P).symm p) :=
    collapseElement_injective e (hl.trans (movingConditionEquiv_symm_val e P p).symm)
  subst l
  exact ⟨σ,hσ,hm⟩

/-- The actual collapsed original order code describes precisely the moved
preorder, even when most original ambient conditions lie outside the hull. -/
theorem pair_mem_collapse_movingOrderTable_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P O : S)
    [Preorder (CodedCondition P.val.value)]
    (hO : O.val.value = SetForcing.forcingOrderTable (P := P.val.value))
    (p q : CodedCondition (collapseElement e P)) :
    letI := movingConditionPreorder e P
    ZFSet.pair p.val q.val ∈ collapseElement e O ↔ p ≤ q := by
  let := movingConditionPreorder e P
  let p' := (movingConditionEquiv e P).symm p
  let q' := (movingConditionEquiv e P).symm q
  have h := pair_mem_collapseElement_iff e (hullConditionElement p') (hullConditionElement q') O
  simp only [p',q',movingConditionEquiv_symm_val,hullConditionElement_value,hO,
    SetForcing.pair_mem_forcingOrderTable] at h
  exact h

/-- The full original table is actually moved to the native order table.
This is equality of original ZF sets, not merely agreement on supplied entries. -/
theorem collapseElement_movingOrderTable
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (P O : S)
    [Preorder (CodedCondition P.val.value)]
    (hO : O.val.value = SetForcing.forcingOrderTable (P := P.val.value)) :
    letI := movingConditionPreorder e P
    collapseElement e O = SetForcing.forcingOrderTable (P := collapseElement e P) := by
  let := movingConditionPreorder e P
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZO,hZ⟩ := (mem_collapseElement e O z).mp hz
    rw [hO,SetForcing.forcingOrderTable,ZFSet.mem_sep] at hZO
    obtain ⟨_,p,q,hpq,hpqle⟩ := hZO
    have hparts := elementary_pair_components_mem S p.val q.val
      ((SetUniverse.ext hpq).symm ▸ Z.property)
    let p' : HullCondition S P.val.value := ⟨p,hparts.1⟩
    let q' : HullCondition S P.val.value := ⟨q,hparts.2⟩
    have heq : ZFSet.pair (movingConditionEquiv e P p').val
        (movingConditionEquiv e P q').val = z := by
      exact (collapseElement_pair e (hullConditionElement p') (hullConditionElement q')
        Z hpq).symm.trans hZ
    rw [← heq]
    exact (SetForcing.pair_mem_forcingOrderTable _ _).mpr
      ((movingCondition_le_iff e P p' q').mpr hpqle)
  · intro hz
    rw [SetForcing.forcingOrderTable,ZFSet.mem_sep] at hz
    obtain ⟨_,p,q,rfl,hpq⟩ := hz
    exact (pair_mem_collapse_movingOrderTable_iff e P O hO p q).mpr hpq

end TuringJump.Models
