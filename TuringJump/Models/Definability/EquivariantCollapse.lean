module

public import TuringJump.Models.Definability.EquivariantName
public import TuringJump.Models.MovingForcing.ZFCExtension

/-! Ambient definable-subset names collapse to the native active-child
constructor. The expanded hull retains the finite witnesses and labels needed
for this transport. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.EquivariantCollapse
open FirstOrder FirstOrder.Language
open CodedCohen (Formula)

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

private def activeLabelClause : expandedMembershipLanguage.BoundedFormula Empty 3 :=
  (CodedCohen.clauseMem (3 : Fin 4) 2 ⊓ CodedCohen.clausePairMem (1 : Fin 4) 0 3).ex

private def activeLabelFormula : expandedMembershipLanguage.Formula (Fin 3) :=
  activeLabelClause.toFormula.relabel (Sum.elim Empty.elim id)

private theorem activeLabelFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (v : Fin 3 → A) :
    activeLabelFormula.Realize v ↔ activeLabelClause.Realize Empty.elim v := by
  simp only [activeLabelFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl

/-- A direct active-label witness is retained by the actual finite expanded
formula; it need not be the original off-hull label. -/
theorem exists_hull_active_label
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (rho sigma : expandedMembershipReduct T)
      (_hr : rho.val.value ∈ activeChildren (P := P) sigma.val.value),
      ∃ q : HullCondition (expandedMembershipReduct T) P,
        ZFSet.pair rho.val.value q.val.val ∈ sigma.val.value := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T hPS rho sigma hr
  let := expandedMembershipReductStructure T
  let v : Fin 3 → expandedMembershipReduct T := ![rho,sigma,⟨⟨P⟩,hPS⟩]
  have he := expandedMembershipReduct_map_formula T activeLabelFormula v
  dsimp only at he
  rw [activeLabelFormula_realize,activeLabelFormula_realize] at he
  have ha : activeLabelClause.Realize Empty.elim (fun i => (v i).val) := by
    simp only [activeLabelClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
      CodedCohen.clauseMem_realize,CodedCohen.clausePairMem_realize]
    obtain ⟨q,hq⟩ := (mem_activeChildren sigma.val.value rho.val.value).mp hr
    exact ⟨⟨q.val⟩,q.mem,hq⟩
  have hh := he.mp ha
  simp only [activeLabelClause,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    CodedCohen.hull_clauseMem_realize,CodedCohen.hull_clausePairMem_realize] at hh
  obtain ⟨q,hq,hpair⟩ := hh
  exact ⟨⟨⟨q.val.value,hq⟩,q.property⟩,hpair⟩

/-- Exact active-child membership transport when the entire original poset
moves. The reverse direction reflects the label witness before transporting. -/
theorem mem_activeChildren_collapse_iff
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (rho sigma : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e rho ∈ activeChildren (P := collapseElement e Pcode) (collapseElement e sigma) ↔
        rho.val.value ∈ activeChildren (P := P) sigma.val.value := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hPS rho sigma
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  constructor
  · intro hr
    obtain ⟨r,hr⟩ := (mem_activeChildren _ _).mp hr
    obtain ⟨R,hR,hpair⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode sigma r hr
    have hEq : R = rho := collapseElement_injective e hR
    subst R
    exact (mem_activeChildren _ _).mpr ⟨((movingConditionEquiv e Pcode).symm r).val,hpair⟩
  · intro hr
    obtain ⟨r,hr⟩ := exists_hull_active_label f T hPS rho sigma hr
    exact (mem_activeChildren _ _).mpr ⟨movingConditionEquiv e Pcode r,
      (pair_movingCondition_mem_collapseElement_iff e Pcode rho sigma r).mpr hr⟩

private theorem lift_activeChildren
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (sigma : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∀ rho : ZFSet, rho ∈ activeChildren (P := collapseElement e Pcode) (collapseElement e sigma) →
      ∃ R : expandedMembershipReduct T, collapseElement e R = rho ∧
        R.val.value ∈ activeChildren (P := P) sigma.val.value := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hPS sigma
  let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  change ∀ rho : ZFSet, rho ∈ activeChildren (P := collapseElement e Pcode) (collapseElement e sigma) → _
  intro rho hr
  obtain ⟨r,hr⟩ := (mem_activeChildren _ _).mp hr
  obtain ⟨R,hR,hpair⟩ := pair_movingCondition_mem_collapseElement_lift e Pcode sigma r hr
  exact ⟨R,hR,(mem_activeChildren _ _).mpr ⟨((movingConditionEquiv e Pcode).symm r).val,hpair⟩⟩


def EntryWitness {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (sigma z : ZFSet) (v : Fin n → activeChildren (P := P) sigma) : Prop :=
  ∃ p : CodedCondition P,
    ZFSet.pair (candidate (P := P) Set.univ phi (fun i => (v i).val) sigma) p.val = z ∧
      ∀ i, SetForcing.ForcesMem p (v i).val sigma

/-- Actual selected finite witnesses, indexed by the original finite formula.
Malformed entries and absent witnesses yield ordinary empty-set defaults. -/
noncomputable def entryWitnessParams {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (sigma z : ZFSet) : Fin n → ZFSet := by
  classical
  exact if h : ∃ v, EntryWitness (P := P) phi sigma z v then
    fun i => (h.choose i).val else fun _ => ∅

theorem entryWitnessParams_spec {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (sigma rho : ZFSet) (p : CodedCondition P)
    (h : ∃ v : Fin n → activeChildren (P := P) sigma,
      (∀ i, SetForcing.ForcesMem p (v i).val sigma) ∧
      candidate (P := P) Set.univ phi (fun i => (v i).val) sigma = rho) :
    (∀ i, entryWitnessParams (P := P) phi sigma (ZFSet.pair rho p.val) i ∈
      activeChildren (P := P) sigma) ∧
    (∀ i, SetForcing.ForcesMem p
      (entryWitnessParams (P := P) phi sigma (ZFSet.pair rho p.val) i) sigma) ∧
    candidate (P := P) Set.univ phi
      (entryWitnessParams (P := P) phi sigma (ZFSet.pair rho p.val)) sigma = rho := by
  classical
  have hex : ∃ v, EntryWitness (P := P) phi sigma (ZFSet.pair rho p.val) v := by
    obtain ⟨v,hv,he⟩ := h
    exact ⟨v,p,congrArg (fun r => ZFSet.pair r p.val) he,hv⟩
  obtain ⟨q,hq,hguard⟩ := hex.choose_spec
  obtain ⟨hc,hqp⟩ := ZFSet.pair_inj.mp hq
  have hqp' : q = p := CodedCondition.ext hqp
  subst q
  simp only [entryWitnessParams,dite_eq_left hex]
  exact ⟨fun i => (hex.choose i).property,hguard,hc⟩

/-- Countably many actual constructor and selected-witness functions. Adding
these to an expanded LS hull realizes closure; no native equality is assumed. -/
noncomputable def collapseFunctions : ℕ → ZFSet → ZFSet → ZFSet
  | 0 => ZFSet.pair
  | 1 => fun sigma _ => equivariantDefName (P := P) Set.univ sigma
  | k+2 => fun a b =>
      match Encodable.decode (α := (Σ n, CodedCohen.Formula n) × ℕ) k with
      | some (⟨n+1,phi⟩,0) => candidate (P := P) Set.univ phi (CodedCohen.valuationDecode n a) b
      | some (⟨n+1,phi⟩,i+1) =>
          if hi : i < n then entryWitnessParams (P := P) phi a b ⟨i,hi⟩ else ∅
      | _ => ∅


@[simp] theorem collapseFunctions_equivariantDefName (a b : ZFSet) :
    collapseFunctions (P := P) 1 a b = equivariantDefName (P := P) Set.univ a := rfl

theorem collapseFunctions_candidate {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (v : Fin n → ZFSet) (sigma : ZFSet) :
    collapseFunctions (P := P)
      (Encodable.encode ((⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n),0)+2)
      (CodedCohen.valuationCode v) sigma = candidate (P := P) Set.univ phi v sigma := by
  simp only [collapseFunctions,Encodable.encodek,CodedCohen.valuationDecode_code]

theorem collapseFunctions_witness {n : ℕ} (phi : CodedCohen.Formula (n+1))
    (i : Fin n) (sigma z : ZFSet) :
    collapseFunctions (P := P)
      (Encodable.encode ((⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n),i.val+1)+2) sigma z =
      entryWitnessParams (P := P) phi sigma z i := by
  simp only [collapseFunctions,Encodable.encodek,dite_eq_left i.isLt]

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

private theorem candidate_mem_hull
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      {n} (phi : CodedCohen.Formula (n+1))
      (v : Fin n → expandedMembershipReduct T) (sigma : expandedMembershipReduct T),
      SetUniverse.mk (candidate (P := P) Set.univ phi (fun i => (v i).val.value)
        sigma.val.value) ∈ expandedMembershipReduct T := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T hn n phi v sigma
  have h := function_mem_hull f hf T
    (Encodable.encode ((⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n),0)+2)
    (CodedCohen.valuationCodeHull (expandedMembershipReduct T) hn v) sigma
  simpa only [CodedCohen.valuationCodeHull_value,collapseFunctions_candidate] using h

private theorem collapse_candidate_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      {n} (phi : CodedCohen.Formula (n+1)) (v : Fin n → expandedMembershipReduct T)
      (sigma W : expandedMembershipReduct T)
      (_hW : W.val.value = candidate (P := P) Set.univ phi
        (fun i => (v i).val.value) sigma.val.value),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      collapseElement e W = candidate (P := collapseElement e Pcode)
        {x | x ∈ transitiveModelSet e} phi (fun i => collapseElement e (v i))
        (collapseElement e sigma) := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS n phi v sigma W hW
  have hv := Fin.comp_snoc (fun z : expandedMembershipReduct T => z.val.value) v sigma
  change (fun i => ((Fin.snoc v sigma : Fin (n+1) → expandedMembershipReduct T) i).val.value) = _ at hv
  have hh := SetForcing.collapseElement_separationName_moving f hfPair T e hn hPS hOS
    (candidateBody phi) (Fin.snoc v sigma) sigma W
    (by rw [hv]; exact hW)
  dsimp only at hh ⊢
  have hc := Fin.comp_snoc (collapseElement e) v sigma
  change (fun i => collapseElement e ((Fin.snoc v sigma : Fin (n+1) → expandedMembershipReduct T) i)) = _ at hc
  simpa only [hc,candidate,Function.comp_def] using hh

private theorem mem_equivariantDefName_entries (S : Set ZFSet) (sigma z : ZFSet) :
    z ∈ equivariantDefName (P := P) S sigma ↔
      ∃ n : ℕ, ∃ phi : CodedCohen.Formula (n+1),
      ∃ v : Fin n → activeChildren (P := P) sigma, ∃ p : CodedCondition P,
      (∀ i, SetForcing.ForcesMem p (v i).val sigma) ∧
      ZFSet.pair (candidate (P := P) S phi (fun i => (v i).val) sigma) p.val = z := by
  let := SetForcing.codedCondition_small P
  rw [equivariantDefName,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨n,phi,v⟩,p⟩,hc⟩,he⟩
    exact ⟨n,phi,v,p,hc,he⟩
  · rintro ⟨n,phi,v,p,hc,he⟩
    exact ⟨⟨(⟨n,phi,v⟩,p),hc⟩,he⟩

/-- Actual native closure for the all-formula constructor. The original name
is first retained by a supplied actual countable operator expansion, and its
native identity is then proved; no native closure equality is an input. -/
theorem exists_hull_equivariantDefName_moving
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (hfPair : ∀ a b, f 0 a b = ZFSet.pair a b)
    (hf : ∀ k, ∃ j, ∀ a b, f j a b = collapseFunctions (P := P) k a b) :
    letI := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (e : ℕ ≃ expandedMembershipReduct T)
      (_hn : ∀ k, finiteOrdinal k ∈ expandedMembershipReduct T)
      (hPS : SetUniverse.mk P ∈ expandedMembershipReduct T)
      (_hOS : SetUniverse.mk (SetForcing.forcingOrderTable (P := P)) ∈ expandedMembershipReduct T)
      (sigma : expandedMembershipReduct T),
      let Pcode : expandedMembershipReduct T := ⟨⟨P⟩,hPS⟩
      letI := movingConditionPreorder e Pcode
      ∃ W : expandedMembershipReduct T,
        W.val.value = equivariantDefName (P := P) Set.univ sigma.val.value ∧
        collapseElement e W = equivariantDefName (P := collapseElement e Pcode)
          {x | x ∈ transitiveModelSet e} (collapseElement e sigma) := by
  let := membershipExpansionStructure (SetForcing.logicalClausePredicates (P := P)) f
  intro T e hn hPS hOS sigma
  let S := expandedMembershipReduct T
  let Pcode : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pcode
  let L := movingConditionOrderIso e Pcode
  let W : S := ⟨⟨equivariantDefName (P := P) Set.univ sigma.val.value⟩,
    by simpa only [collapseFunctions_equivariantDefName] using function_mem_hull f hf T 1 sigma sigma⟩
  refine ⟨W,rfl,?_⟩
  have hmem (R : S) (Q : HullCondition S P) :
      SetForcing.ForcesMem Q.val R.val.value sigma.val.value ↔
      SetForcing.ForcesMem (L Q) (collapseElement e R) (collapseElement e sigma) := by
    exact SetForcing.logicalForcing_moving_collapse f hfPair T e hn hPS hOS
      (.mem (0 : Fin 2) 1) ![R,sigma] Q
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨Z,hZ,hcollapse⟩ := (mem_collapseElement e W z).mp hz
    obtain ⟨n,phi,v,p,hguard,hpair⟩ := (mem_equivariantDefName_entries Set.univ sigma.val.value Z.val.value).mp hZ
    let rho := candidate (P := P) Set.univ phi (fun i => (v i).val) sigma.val.value
    have hparts := elementary_pair_components_mem S rho p.val
      ((SetUniverse.ext hpair).symm ▸ Z.property)
    let Rho : S := ⟨⟨rho⟩,hparts.1⟩
    let Q : HullCondition S P := ⟨p,hparts.2⟩
    have hw := entryWitnessParams_spec phi sigma.val.value rho p ⟨v,hguard,rfl⟩
    let w := entryWitnessParams (P := P) phi sigma.val.value (ZFSet.pair rho p.val)
    have hwS : ∀ i, SetUniverse.mk (w i) ∈ S := by
      intro i
      have hh := function_mem_hull f hf T
        (Encodable.encode ((⟨n+1,phi⟩ : Σ n, CodedCohen.Formula n),i.val+1)+2) sigma Z
      rw [← hpair,collapseFunctions_witness] at hh
      exact hh
    let V : Fin n → S := fun i => ⟨⟨w i⟩,hwS i⟩
    have hc := collapse_candidate_moving f hfPair T e hn hPS hOS phi V sigma Rho hw.2.2.symm
    have hzp : collapseElement e Z = ZFSet.pair (collapseElement e Rho) (L Q).val :=
      collapseElement_pair e Rho (hullConditionElement Q) Z hpair.symm
    rw [← hcollapse,hzp]
    apply (pair_mem_equivariantDefName _ _ _ (L Q)).mpr
    refine ⟨n,phi,(fun i => ⟨collapseElement e (V i),
      (mem_activeChildren_collapse_iff f T e hPS (V i) sigma).mpr (hw.1 i)⟩),?_,hc.symm⟩
    intro i
    exact (hmem (V i) Q).mp (hw.2.1 i)
  · intro hz
    obtain ⟨n,phi,v,p,hguard,hpair⟩ :=
      (mem_equivariantDefName_entries (P := collapseElement e Pcode) _ _ z).mp hz
    have hV : ∀ i : Fin n, ∃ R : S, collapseElement e R = (v i).val ∧
        R.val.value ∈ activeChildren (P := P) sigma.val.value :=
      fun i => lift_activeChildren f T e hPS sigma (v i).val (v i).property
    choose V hV hbound using hV
    let Q := L.symm p
    have hQ : L Q = p := L.apply_symm_apply p
    let Rho : S := ⟨⟨candidate (P := P) Set.univ phi (fun i => (V i).val.value) sigma.val.value⟩,
      candidate_mem_hull f hf T hn phi V sigma⟩
    have hc := collapse_candidate_moving f hfPair T e hn hPS hOS phi V sigma Rho rfl
    have hvfun : (fun i => collapseElement e (V i)) = (fun i => (v i).val) := funext hV
    rw [hvfun] at hc
    have hm : ZFSet.pair Rho.val.value Q.val.val ∈ W.val.value := by
      apply (pair_mem_equivariantDefName _ _ _ Q.val).mpr
      refine ⟨n,phi,(fun i => ⟨(V i).val.value,hbound i⟩),?_,rfl⟩
      intro i
      apply (hmem (V i) Q).mpr
      simpa only [hQ,hV i] using hguard i
    have hh := (pair_movingCondition_mem_collapseElement_iff e Pcode Rho W Q).mpr hm
    change ZFSet.pair (collapseElement e Rho) (L Q).val ∈ collapseElement e W at hh
    rw [hc,hQ] at hh
    exact hpair ▸ hh



end TuringJump.Models.DefinabilityName.EquivariantCollapse
