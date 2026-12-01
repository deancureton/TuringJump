module

public import TuringJump.Models.SetForcing.UnionName
public import TuringJump.Models.MovingForcing.LogicalCollapse

/-! Transport of the actual union constructor on an arbitrary moving poset. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.MovingUnionNameCollapse
open FirstOrder

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- The actual parsed two-level witnesses; raw junk has no witness. -/
def EntryWitness (sigma z : ZFSet) (v : Fin 3 → ZFSet) : Prop :=
  ∃ (rho : ZFSet) (p q r : CodedCondition P),
    v = ![v 0,p.val,q.val] ∧
    ZFSet.pair (v 0) p.val ∈ sigma ∧ ZFSet.pair rho q.val ∈ v 0 ∧
    r ≤ p ∧ r ≤ q ∧ ZFSet.pair rho r.val = z

noncomputable def entryWitness (sigma z : ZFSet) : Fin 3 → ZFSet := by
  classical
  exact if h : ∃ v, EntryWitness (P := P) sigma z v then h.choose else fun _ => ∅

private theorem mem_union_entries (sigma z : ZFSet) :
    z ∈ SetForcing.codedUnionName (P := P) sigma ↔
      ∃ rho s, ZFSet.pair rho s = z ∧
        ∃ tau, ∃ p q r : CodedCondition P,
          ZFSet.pair tau p.val ∈ sigma ∧ ZFSet.pair rho q.val ∈ tau ∧
          r.val = s ∧ r ≤ p ∧ r ≤ q := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,_,rfl,(SetForcing.pair_mem_codedUnionName _ _ _).mp (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩
  · rintro ⟨rho,s,rfl,h⟩
    exact (SetForcing.pair_mem_codedUnionName _ _ _).mpr h

theorem entryWitness_spec (sigma rho : ZFSet) (s : CodedCondition P)
    (h : ZFSet.pair rho s.val ∈ SetForcing.codedUnionName (P := P) sigma) :
    ∃ p q : CodedCondition P,
      (entryWitness (P := P) sigma (ZFSet.pair rho s.val)) 1 = p.val ∧
      (entryWitness (P := P) sigma (ZFSet.pair rho s.val)) 2 = q.val ∧
      ZFSet.pair ((entryWitness (P := P) sigma (ZFSet.pair rho s.val)) 0) p.val ∈ sigma ∧
      ZFSet.pair rho q.val ∈ (entryWitness (P := P) sigma (ZFSet.pair rho s.val)) 0 ∧
      s ≤ p ∧ s ≤ q := by
  classical
  obtain ⟨tau,p,q,r,hp,hq,hr,hrp,hrq⟩ :=
    (SetForcing.pair_mem_codedUnionName _ _ _).mp h
  have hrs : r = s := CodedCondition.ext hr
  subst r
  have hex : ∃ v, EntryWitness (P := P) sigma (ZFSet.pair rho s.val) v :=
    ⟨![tau,p.val,q.val],rho,p,q,s,rfl,hp,hq,hrp,hrq,rfl⟩
  obtain ⟨rho',p',q',r',hv,hp',hq',hrp',hrq',he⟩ := hex.choose_spec
  obtain ⟨hrho,hs⟩ := ZFSet.pair_inj.mp he
  have hrs' : r' = s := CodedCondition.ext hs
  subst rho'; subst r'
  simp only [entryWitness,dite_eq_left hex]
  refine ⟨p',q',?_,?_,hp',hq',hrp',hrq'⟩
  · exact congrFun hv 1
  · exact congrFun hv 2

/-- Concrete countable binary operators: pairing, union, and three selected witnesses. -/
noncomputable def collapseFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => ZFSet.pair
  | 1 => fun sigma _ => SetForcing.codedUnionName (P := P) sigma
  | k+2 => fun sigma z => if h : k < 3 then entryWitness (P := P) sigma z ⟨k,h⟩ else ∅


@[simp] theorem collapseFunctions_union (a b : ZFSet) :
    collapseFunctions (P := P) 1 a b = SetForcing.codedUnionName (P := P) a := rfl

@[simp] theorem collapseFunctions_witness (i : Fin 3) (a b : ZFSet) :
    collapseFunctions (P := P) (i.val+2) a b = entryWitness (P := P) a b i := by
  simp only [collapseFunctions,dite_eq_left i.isLt]

private theorem function_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (k : ℕ) (x y : expandedMembershipReduct T),
      SetUniverse.mk (collapseFunctions (P := P) k x.val.value y.val.value) ∈
        expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T k x y
  obtain ⟨j,hj⟩ := hf k
  rw [← hj]
  exact T.toSubstructure.fun_mem
    (Sum.inr (⟨j,rfl⟩ : membershipExpansionLanguage.Functions 2))
    ![x.val,y.val] (by intro i; exact Fin.cases x.property (fun j => Fin.cases y.property (fun k => Fin.elim0 k) j) i)

/-- Actual original constructor retention and native identity, with no native closure premise. -/
theorem exists_hull_unionName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (_hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (sigma : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∃ W : expandedMembershipReduct T,
        W.val.value = SetForcing.codedUnionName (P := P) sigma.val.value ∧
        collapseElement e W = SetForcing.codedUnionName (P := collapseElement e Pcode)
          (collapseElement e sigma) := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hPS hOS sigma
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  let W : S := ⟨⟨SetForcing.codedUnionName (P := P) sigma.val.value⟩,
    by simpa only [collapseFunctions_union] using function_mem_hull f hf T 1 sigma sigma⟩
  refine ⟨W,rfl,?_⟩
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,hcollapse⟩ := (mem_collapseElement e W z).mp hz
    obtain ⟨rho,s,hpair,tau,p,q,r,hp,hq,hrs,hrp,hrq⟩ :=
      (mem_union_entries sigma.val.value Z.val.value).mp hZ
    have hparts := elementary_pair_components_mem S rho s
      ((SetUniverse.ext hpair).symm ▸ Z.property)
    let Rho : S := ⟨⟨rho⟩,hparts.1⟩
    let Qs : HullCondition S P := ⟨⟨s,hrs ▸ r.mem⟩,hparts.2⟩
    have hsunion : ZFSet.pair rho Qs.val.val ∈ SetForcing.codedUnionName (P := P) sigma.val.value :=
      hpair.symm ▸ hZ
    obtain ⟨p',q',hpval,hqval,hp',hq',hsp,hsq⟩ := entryWitness_spec _ _ Qs.val hsunion
    let w := entryWitness (P := P) sigma.val.value Z.val.value
    have hw : ∀ i, SetUniverse.mk (w i) ∈ S := by
      intro i
      simpa only [collapseFunctions_witness] using function_mem_hull f hf T (i.val+2) sigma Z
    have hpS : SetUniverse.mk p'.val ∈ S := by
      rw [← hpval, hpair]
      exact hw 1
    have hqS : SetUniverse.mk q'.val ∈ S := by
      rw [← hqval, hpair]
      exact hw 2
    let Tau : S := ⟨⟨w 0⟩,hw 0⟩
    let Qp : HullCondition S P := ⟨p',hpS⟩
    let Qq : HullCondition S P := ⟨q',hqS⟩
    have hpT : ZFSet.pair Tau.val.value Qp.val.val ∈ sigma.val.value := by
      simpa only [Tau,w,← hpair] using hp'
    have hqT : ZFSet.pair Rho.val.value Qq.val.val ∈ Tau.val.value := by
      simpa only [Tau,w,← hpair] using hq'
    have hzpair : collapseElement e Z = ZFSet.pair (collapseElement e Rho) (L Qs).val :=
      collapseElement_pair e Rho (hullConditionElement Qs) Z hpair.symm
    rw [← hcollapse,hzpair]
    apply (SetForcing.pair_mem_codedUnionName _ _ _).mpr
    exact ⟨collapseElement e Tau,L Qp,L Qq,L Qs,
      (pair_movingCondition_mem_collapseElement_iff e Pcode Tau sigma Qp).mpr hpT,
      (pair_movingCondition_mem_collapseElement_iff e Pcode Rho Tau Qq).mpr hqT,
      rfl,(L.map_rel_iff).mpr hsp,(L.map_rel_iff).mpr hsq⟩
  · intro hz
    obtain ⟨rho,s,hpair,tau,p,q,r,hp,hq,hrs,hrp,hrq⟩ :=
      (mem_union_entries (P := collapseElement e Pcode) (collapseElement e sigma) z).mp hz
    obtain ⟨Tau,hTau,hpT⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode sigma p hp
    have hq' : ZFSet.pair rho q.val ∈ collapseElement e Tau := hTau.symm ▸ hq
    obtain ⟨Rho,hRho,hqT⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode Tau q hq'
    let Qp := L.symm p
    let Qq := L.symm q
    let Qr := L.symm r
    have hm : ZFSet.pair Rho.val.value Qr.val.val ∈ W.val.value := by
      apply (SetForcing.pair_mem_codedUnionName _ _ _).mpr
      exact ⟨Tau.val.value,Qp.val,Qq.val,Qr.val,hpT,hqT,rfl,
        L.symm.monotone hrp,L.symm.monotone hrq⟩
    have hh := (pair_movingCondition_mem_collapseElement_iff e Pcode Rho W Qr).mpr hm
    change ZFSet.pair (collapseElement e Rho) (L Qr).val ∈ collapseElement e W at hh
    rw [L.apply_symm_apply,hRho,hrs] at hh
    exact hpair ▸ hh


end TuringJump.Models.MovingUnionNameCollapse
