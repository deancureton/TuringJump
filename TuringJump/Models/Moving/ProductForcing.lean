module

public import TuringJump.Models.SetForcing.Product
public import TuringJump.Models.Collapse.MovingConditions

/-! Products in the original hull collapse to actual products, with the
original product order transported on precisely the retained conditions. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder SetForcing
set_option backward.isDefEq.respectTransparency false

theorem collapseElement_product
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q PQ : S) (hPQ : PQ.val.value = ZFSet.prod P.val.value Q.val.value) :
    collapseElement e PQ = ZFSet.prod (collapseElement e P) (collapseElement e Q) := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨r,hr,rfl⟩ := (mem_collapseElement e PQ z).mp hz
    obtain ⟨p,hp,q,hq,he⟩ := ZFSet.mem_prod.mp (hPQ ▸ hr)
    have hc := elementary_pair_components_mem S p q ((congrArg SetUniverse.mk he).symm ▸ r.property)
    let p' : S := ⟨⟨p⟩,hc.1⟩
    let q' : S := ⟨⟨q⟩,hc.2⟩
    rw [collapseElement_pair e p' q' r he]
    exact ZFSet.mem_prod.mpr ⟨_,(collapseElement_mem_iff e p' P).mpr hp,
      _,(collapseElement_mem_iff e q' Q).mpr hq,rfl⟩
  · intro hz
    obtain ⟨p,hp,q,hq,rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨p',hp',rfl⟩ := (mem_collapseElement e P p).mp hp
    obtain ⟨q',hq',rfl⟩ := (mem_collapseElement e Q q).mp hq
    apply (pair_mem_collapseElement_iff e p' q' PQ).mpr
    rw [hPQ]
    exact ZFSet.mem_prod.mpr ⟨_,hp',_,hq',rfl⟩

/-- Pairing retained conditions never requires retaining all conditions. -/
def hullProductCondition
    {S : membershipLanguage.ElementarySubstructure SetUniverse} {P Q : ZFSet}
    (p : HullCondition S P) (q : HullCondition S Q) : HullCondition S (ZFSet.prod P Q) :=
  ⟨productCondition p.val q.val, elementary_pair_mem S (hullConditionElement p)
    (hullConditionElement q)⟩

/-- Every retained product condition has retained components. -/
noncomputable def hullProductEquiv
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (P Q : ZFSet) :
    HullCondition S (ZFSet.prod P Q) ≃ (HullCondition S P × HullCondition S Q) :=
  (Equiv.ofBijective (fun pq : HullCondition S P × HullCondition S Q =>
    hullProductCondition pq.1 pq.2) ⟨by
      intro x y h
      have he := ZFSet.pair_inj.mp (congrArg (fun r => r.val.val) h)
      exact Prod.ext (Subtype.ext (CodedCondition.ext he.1))
        (Subtype.ext (CodedCondition.ext he.2)), by
      intro r
      obtain ⟨p,hp,q,hq,he⟩ := ZFSet.mem_prod.mp r.val.mem
      have hc := elementary_pair_components_mem S p q
        ((congrArg SetUniverse.mk he).symm ▸ r.property)
      exact ⟨(⟨⟨p,hp⟩,hc.1⟩,⟨⟨q,hq⟩,hc.2⟩),
        Subtype.ext (CodedCondition.ext he.symm)⟩⟩).symm

@[simp] theorem hullProductEquiv_pair
    {S : membershipLanguage.ElementarySubstructure SetUniverse} {P Q : ZFSet}
    (p : HullCondition S P) (q : HullCondition S Q) :
    hullProductEquiv S P Q (hullProductCondition p q) = (p,q) :=
  (hullProductEquiv S P Q).apply_symm_apply (p,q)

/-- Product decomposition respects exactly the original product preorder. -/
noncomputable def hullProductOrderIso
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (P Q : ZFSet)
    [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)] :
    HullCondition S (ZFSet.prod P Q) ≃o (HullCondition S P × HullCondition S Q) :=
  { hullProductEquiv S P Q with
    map_rel_iff' := by
      intro r s
      obtain ⟨⟨p,q⟩,rfl⟩ := (hullProductEquiv S P Q).symm.surjective r
      obtain ⟨⟨p',q'⟩,rfl⟩ := (hullProductEquiv S P Q).symm.surjective s
      change (hullProductEquiv S P Q (hullProductCondition p q)).1 ≤
          (hullProductEquiv S P Q (hullProductCondition p' q')).1 ∧
          (hullProductEquiv S P Q (hullProductCondition p q)).2 ≤
          (hullProductEquiv S P Q (hullProductCondition p' q')).2 ↔ _
      simp only [hullProductEquiv_pair]
      exact (productCondition_le_iff p.val p'.val q.val q'.val).symm }

/-- The retained original product object. Any retained PQ equal to the
original product is this same hull element by subtype extensionality. -/
abbrev hullProductElement
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (P Q : S)
    (h : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ S) : S :=
  ⟨⟨ZFSet.prod P.val.value Q.val.value⟩,h⟩

/-- Actual moving product order is the actual product of the moving orders.
The codomain is the existing set-coded product, not a third abstract poset. -/
noncomputable def movingProductOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) (h : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ S)
    [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)] :
    letI := movingConditionPreorder e P
    letI := movingConditionPreorder e Q
    letI := movingConditionPreorder e (hullProductElement P Q h)
    CodedCondition (collapseElement e (hullProductElement P Q h)) ≃o
      CodedCondition (ZFSet.prod (collapseElement e P) (collapseElement e Q)) := by
  letI := movingConditionPreorder e P
  letI := movingConditionPreorder e Q
  letI := movingConditionPreorder e (hullProductElement P Q h)
  let F : (HullCondition S P.val.value × HullCondition S Q.val.value) ≃o
      (CodedCondition (collapseElement e P) × CodedCondition (collapseElement e Q)) :=
    { Equiv.prodCongr (movingConditionEquiv e P) (movingConditionEquiv e Q) with
      map_rel_iff' := by
        intro p q
        exact and_congr (movingCondition_le_iff e P p.1 q.1)
          (movingCondition_le_iff e Q p.2 q.2) }
  let E := ((movingConditionOrderIso e (hullProductElement P Q h)).symm.trans
    (hullProductOrderIso S P.val.value Q.val.value)).trans
    F
  exact E.trans { (productConditionEquiv (collapseElement e P) (collapseElement e Q)).symm with
    map_rel_iff' := by
      intro p q
      change productCondition p.1 p.2 ≤ productCondition q.1 q.2 ↔ _
      exact productCondition_le_iff _ _ _ _ }

/-- Every raw condition code is fixed by the native product order isomorphism. -/
@[simp] theorem movingProductOrderIso_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) (h : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ S)
    [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
    (r : CodedCondition (collapseElement e (hullProductElement P Q h))) :
    (movingProductOrderIso e P Q h r).val = r.val := by
  obtain ⟨r',rfl⟩ := (movingConditionEquiv e (hullProductElement P Q h)).surjective r
  obtain ⟨⟨p,q⟩,rfl⟩ := (hullProductEquiv S P.val.value Q.val.value).symm.surjective r'
  change (productCondition
    (movingConditionEquiv e P ((hullProductEquiv S P.val.value Q.val.value
      ((movingConditionEquiv e (hullProductElement P Q h)).symm
        (movingConditionEquiv e (hullProductElement P Q h) (hullProductCondition p q)))).1))
    (movingConditionEquiv e Q ((hullProductEquiv S P.val.value Q.val.value
      ((movingConditionEquiv e (hullProductElement P Q h)).symm
        (movingConditionEquiv e (hullProductElement P Q h) (hullProductCondition p q)))).2))).val = _
  simp only [Equiv.symm_apply_apply,hullProductEquiv_pair,productCondition_val,movingConditionEquiv_val]
  exact (collapseElement_pair e (hullConditionElement p) (hullConditionElement q)
    (hullConditionElement (hullProductCondition p q)) rfl).symm

/-- Transport of a retained pair, in particular the pair of top conditions. -/
@[simp] theorem movingProductOrderIso_pair
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (P Q : S) (h : SetUniverse.mk (ZFSet.prod P.val.value Q.val.value) ∈ S)
    [Preorder (CodedCondition P.val.value)] [Preorder (CodedCondition Q.val.value)]
    (p : HullCondition S P.val.value) (q : HullCondition S Q.val.value) :
    movingProductOrderIso e P Q h
      (movingConditionEquiv e (hullProductElement P Q h) (hullProductCondition p q)) =
      productCondition (movingConditionEquiv e P p) (movingConditionEquiv e Q q) := by
  apply CodedCondition.ext
  rw [movingProductOrderIso_val,productCondition_val,movingConditionEquiv_val]
  exact collapseElement_pair e (hullConditionElement p) (hullConditionElement q)
    (hullConditionElement (hullProductCondition p q)) rfl


end TuringJump.Models
