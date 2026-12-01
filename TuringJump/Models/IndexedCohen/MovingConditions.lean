module

public import TuringJump.Models.IndexedCohen.Coding
public import TuringJump.Models.Moving.CollapseForcing
public import TuringJump.Models.Collapse.SetOperations

/-! Literal transport of finite indexed Cohen graphs through an elementary hull.
The original index set is arbitrary; only retained original objects are moved. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder

variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)

/-- Collapse of an actually finite retained set is actually finite. -/
theorem finite_mem_collapseElement (x : S)
    (hx : {z : ZFSet | z ∈ x.val.value}.Finite) :
    {z : ZFSet | z ∈ collapseElement e x}.Finite := by
  have hf : {z : S | z.val.value ∈ x.val.value}.Finite :=
    Set.Finite.of_injOn (f := fun z : S => z.val.value) (fun _ h => h)
      (fun _ _ _ _ h => Subtype.ext (SetUniverse.ext h)) hx
  apply (hf.image (collapseElement e)).subset
  intro z hz
  obtain ⟨y,hy,he⟩ := (mem_collapseElement e x z).mp hz
  exact ⟨y,hy,he⟩

private def insertB {n : ℕ} (x y p : Fin n) :
    membershipLanguage.BoundedFormula Empty n :=
  ((memB (Fin.last n) p.castSucc).iff
    ((eqB (Fin.last n) x.castSucc) ⊔ (memB (Fin.last n) y.castSucc))).all

private theorem insertB_realize {n : ℕ} (x y p : Fin n) (v : Fin n → SetUniverse) :
    (insertB x y p).Realize default v ↔
      (v p).value = insert (v x).value (v y).value := by
  simp only [insertB, FirstOrder.Language.BoundedFormula.realize_all,
    FirstOrder.Language.BoundedFormula.realize_iff,
    FirstOrder.Language.BoundedFormula.realize_sup, memB_realize, eqB_realize,
    Fin.snoc_last, Fin.snoc_castSucc, SetUniverse.ext_iff]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    simpa only [ZFSet.mem_insert_iff] using h ⟨z⟩
  · intro h z
    rw [h,ZFSet.mem_insert_iff]

private theorem elementary_insert_mem (x y : S) :
    SetUniverse.mk (insert x.val.value y.val.value) ∈ S := by
  let phi := insertB (0 : Fin 3) 1 2
  have spec := insertB_realize (0 : Fin 3) 1 2
  have hex : phi.ex.Realize (S.subtype ∘ default) (S.subtype ∘ ![x,y]) := by
    rw [FirstOrder.Language.BoundedFormula.realize_ex]
    exact ⟨⟨insert x.val.value y.val.value⟩,(spec _).mpr rfl⟩
  have h := (S.subtype.map_boundedFormula phi.ex default ![x,y]).mp hex
  rw [FirstOrder.Language.BoundedFormula.realize_ex] at h
  obtain ⟨z,hz⟩ := h
  have hz' := (S.subtype.map_boundedFormula phi default (Fin.snoc ![x,y] z)).mpr hz
  have he : z.val.value = insert x.val.value y.val.value := (spec _).mp hz'
  exact (SetUniverse.ext he) ▸ z.property

private theorem elementary_finRange_mem (hn : ∀ n, finiteOrdinal n ∈ S)
    (n : ℕ) (f : Fin n → S) :
    SetUniverse.mk (ZFSet.range (fun i => (f i).val.value)) ∈ S := by
  induction n with
  | zero =>
    have he : ZFSet.range (fun i => (f i).val.value) = (finiteOrdinal 0).value := by
      rw [finiteOrdinal_zero_value]
      ext z
      simp only [ZFSet.mem_range,ZFSet.notMem_empty,iff_false]
      rintro ⟨i,_⟩
      exact i.elim0
    exact (SetUniverse.ext he).symm ▸ hn 0
  | succ n ih =>
    have he : ZFSet.range (fun i => (f i).val.value) =
        insert (f (Fin.last n)).val.value
          (ZFSet.range (fun i : Fin n => (f i.castSucc).val.value)) := by
      ext z
      simp only [ZFSet.mem_range,ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨i,hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inl hi.symm
        | cast i => exact Or.inr ⟨i,hi⟩
      · rintro (rfl | ⟨i,hi⟩)
        · exact ⟨Fin.last n,rfl⟩
        · exact ⟨i.castSucc,hi⟩
    rw [he]
    exact elementary_insert_mem (f (Fin.last n))
      ⟨⟨ZFSet.range (fun i : Fin n => (f i.castSucc).val.value)⟩,ih _⟩

private theorem elementary_finiteRange_mem (hn : ∀ n, finiteOrdinal n ∈ S)
    {α : Type*} [Fintype α] (f : α → S) :
    SetUniverse.mk (ZFSet.range (fun i => (f i).val.value)) ∈ S := by
  have he : ZFSet.range (fun i => (f i).val.value) =
      ZFSet.range (fun i => (f ((Fintype.equivFin α).symm i)).val.value) := by
    ext z
    simp only [ZFSet.mem_range]
    exact ⟨fun ⟨i,hi⟩ => ⟨Fintype.equivFin α i,by simpa using hi⟩,
      fun ⟨i,hi⟩ => ⟨(Fintype.equivFin α).symm i,hi⟩⟩
  rw [he]
  exact elementary_finRange_mem hn _ _

namespace IndexedCohen.Coding

/-- Original ordinal bits are fixed by the actual collapse. -/
@[simp] theorem collapseElement_bitCode (hn : ∀ n, finiteOrdinal n ∈ S) (b : Bool) :
    collapseElement e ⟨⟨bitCode b⟩,hn b.toNat⟩ = bitCode b :=
  collapseElement_numeral e hn b.toNat

/-- Every collapsed edge of a retained graph still has an actual native index
and one of the two original ordinal bits. -/
theorem mem_collapse_code_edge (hn : ∀ n, finiteOrdinal n ∈ S) (I f : S)
    (p : Condition I.val.value) (hp : f.val.value = code p)
    {z : ZFSet} (hz : z ∈ collapseElement e f) :
    ∃ i : collapseElement e I, ∃ b : Bool, entryCode (i,b) = z := by
  obtain ⟨Z,hZ,rfl⟩ := (mem_collapseElement e f z).mp hz
  rw [hp,mem_code] at hZ
  obtain ⟨⟨i,b⟩,hi,he⟩ := hZ
  have hparts := elementary_pair_components_mem S i.val (bitCode b)
    ((SetUniverse.ext he) ▸ Z.property)
  let j : S := ⟨⟨i.val⟩,hparts.1⟩
  let c : S := ⟨⟨bitCode b⟩,hn b.toNat⟩
  refine ⟨⟨collapseElement e j,(collapseElement_mem_iff e j I).mpr i.property⟩,b,?_⟩
  have h := collapseElement_pair e j c Z he.symm
  rw [show collapseElement e c = bitCode b from collapseElement_bitCode e hn b] at h
  exact h.symm

/-- Functionality reflects through original pair entries, with literal bits. -/
theorem collapse_code_functional (hn : ∀ n, finiteOrdinal n ∈ S) (I f : S)
    (p : Condition I.val.value) (hp : f.val.value = code p)
    (i : ZFSet) (a b : Bool)
    (ha : ZFSet.pair i (bitCode a) ∈ collapseElement e f)
    (hb : ZFSet.pair i (bitCode b) ∈ collapseElement e f) : a = b := by
  obtain ⟨X,A,hX,hA,ha⟩ := pair_mem_collapseElement_lift e f ha
  obtain ⟨Y,B,hY,hB,hb⟩ := pair_mem_collapseElement_lift e f hb
  have hXY : X = Y := collapseElement_injective e (hX.trans hY.symm)
  have hAA : A = ⟨⟨bitCode a⟩,hn a.toNat⟩ := collapseElement_injective e
    (hA.trans (collapseElement_bitCode e hn a).symm)
  have hBB : B = ⟨⟨bitCode b⟩,hn b.toNat⟩ := collapseElement_injective e
    (hB.trans (collapseElement_bitCode e hn b).symm)
  subst Y
  rw [hAA,hp] at ha
  rw [hBB,hp] at hb
  exact bitCode_injective (code_functional p X.val.value _ _ ha hb)

/-- Forward transport constructs a genuine finite native condition, rather
than postulating a condition structure with the required properties. -/
theorem collapse_code_is_condition (hn : ∀ n, finiteOrdinal n ∈ S) (I f : S)
    (p : Condition I.val.value) (hp : f.val.value = code p) :
    ∃ q : Condition (collapseElement e I), code q = collapseElement e f := by
  classical
  let g : Set ((collapseElement e I) × Bool) :=
    {x | entryCode x ∈ collapseElement e f}
  have hfin : g.Finite := Set.Finite.of_injOn (f := entryCode)
    (fun _ h => h) (fun _ _ _ _ h => entryCode_injective h)
    (finite_mem_collapseElement e f (hp ▸ finite_code p))
  let q : Condition (collapseElement e I) := ⟨hfin.toFinset,by
    intro i a b ha hb
    exact collapse_code_functional e hn I f p hp i.val a b
      ((hfin.mem_toFinset (a := (i,a))).mp ha) ((hfin.mem_toFinset (a := (i,b))).mp hb)⟩
  refine ⟨q,?_⟩
  ext z
  rw [mem_code]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hfin.mem_toFinset (a := x)).mp hx
  · intro hz
    obtain ⟨i,b,he⟩ := mem_collapse_code_edge e hn I f p hp hz
    refine ⟨(i,b), ?_, he⟩
    exact (hfin.mem_toFinset (a := (i,b))).mpr
      (show entryCode (i,b) ∈ collapseElement e f from he.symm ▸ hz)

/-- Every actual native finite pattern lifts to an original finite graph whose
literal code is retained. The choices are external finite-graph constructions. -/
theorem exists_retained_code (hn : ∀ n, finiteOrdinal n ∈ S) (I : S)
    (p : Condition (collapseElement e I)) :
    ∃ q : Condition I.val.value, ∃ f : S,
      f.val.value = code q ∧ collapseElement e f = code p := by
  classical
  have hex (i : collapseElement e I) : ∃ j : S,
      j.val.value ∈ I.val.value ∧ collapseElement e j = i.val :=
    (mem_collapseElement e I i.val).mp i.property
  choose l hl using hex
  let emb : (collapseElement e I) ↪ I.val.value :=
    ⟨fun i => ⟨(l i).val.value,(hl i).1⟩,by
      intro i j h
      have he : l i = l j := Subtype.ext (SetUniverse.ext (congrArg Subtype.val h))
      exact Subtype.ext ((hl i).2.symm.trans
        ((congrArg (collapseElement e) he).trans (hl j).2))⟩
  let q := Condition.map emb p
  let E (x : p.graph) : S :=
    ⟨⟨ZFSet.pair (l x.val.1).val.value (bitCode x.val.2)⟩,
      elementary_pair_mem S (l x.val.1) ⟨⟨bitCode x.val.2⟩,hn x.val.2.toNat⟩⟩
  let f : S := ⟨⟨ZFSet.range (fun x => (E x).val.value)⟩,
    elementary_finiteRange_mem hn E⟩
  refine ⟨q,f,?_,?_⟩
  · ext z
    simp only [f,ZFSet.mem_range,mem_code]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨(emb x.val.1,x.val.2),
        (Condition.mem_map).mpr ⟨x.val.1,rfl,x.property⟩,rfl⟩
    · rintro ⟨⟨i,b⟩,hx,rfl⟩
      obtain ⟨j,hj,hp⟩ := Condition.mem_map.mp hx
      subst i
      exact ⟨⟨(j,b),hp⟩,rfl⟩
  · have hE (x : p.graph) : collapseElement e (E x) = entryCode x.val := by
      have h := collapseElement_pair e (l x.val.1)
        ⟨⟨bitCode x.val.2⟩,hn x.val.2.toNat⟩ (E x) rfl
      rw [(hl x.val.1).2,collapseElement_bitCode] at h
      exact h
    ext z
    rw [mem_collapseElement,mem_code]
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      obtain ⟨x,hx⟩ := ZFSet.mem_range.mp hZ
      have he : E x = Z := Subtype.ext (SetUniverse.ext hx)
      exact ⟨x.val,x.property,(hE x).symm.trans (congrArg (collapseElement e) he)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨E ⟨x,hx⟩,ZFSet.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩,hE ⟨x,hx⟩⟩

/-- The collapsed original poset is literally the full indexed Cohen poset
on the collapsed index set, for arbitrary original index sets. -/
theorem collapseElement_indexedCohenConditionSet (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value) :
    collapseElement e P = conditionSet (collapseElement e I) := by
  ext z
  rw [mem_collapseElement,mem_conditionSet]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨p,hp⟩ := mem_conditionSet.mp (hP ▸ hf)
    exact collapse_code_is_condition e hn I f p hp.symm
  · rintro ⟨p,rfl⟩
    obtain ⟨q,f,hf,he⟩ := exists_retained_code e hn I p
    exact ⟨f,hP.symm ▸ mem_conditionSet.mpr ⟨q,hf.symm⟩,he⟩

/-- Canonical original graph order on an equal condition-set object. -/
@[instance_reducible] noncomputable def indexedCohenPreorderOfEq (I P : ZFSet)
    (hP : P = conditionSet I) : Preorder (CodedCondition P) :=
  hP.symm ▸ (forcingPartialOrder I).toPreorder

theorem indexedCohenPreorderOfEq_le_iff (I P : ZFSet)
    (hP : P = conditionSet I) (p q : CodedCondition P) :
    letI := indexedCohenPreorderOfEq I P hP
    p ≤ q ↔ q.val ⊆ p.val := by
  subst P
  rfl

/-- Literal identity of condition codes across the proved set equality. -/
noncomputable def nativeIndexedCohenConditionEquiv (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value) :
    CodedCondition (collapseElement e P) ≃
      CodedCondition (conditionSet (collapseElement e I)) :=
  conditionEquivOfEq (collapseElement_indexedCohenConditionSet e hn I P hP)


/-- The actual moved preorder is order-isomorphic to the independently defined
native indexed Cohen order, by the literal identity on collapsed graph codes. -/
noncomputable def nativeIndexedCohenConditionOrderIso (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value) :
    letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
    letI := movingConditionPreorder e P
    CodedCondition (collapseElement e P) ≃o
      CodedCondition (conditionSet (collapseElement e I)) := by
  letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
  letI := movingConditionPreorder e P
  exact { nativeIndexedCohenConditionEquiv e hn I P hP with
    map_rel_iff' := by
      intro p q
      change q.val ⊆ p.val ↔
        ((movingConditionEquiv e P).symm p).val ≤
          ((movingConditionEquiv e P).symm q).val
      rw [indexedCohenPreorderOfEq_le_iff]
      have h := collapseElement_subset_iff e
        (hullConditionElement ((movingConditionEquiv e P).symm q))
        (hullConditionElement ((movingConditionEquiv e P).symm p))
      simpa only [movingConditionEquiv_symm_val,hullConditionElement_value] using h }


/-- The retained original conditions are exactly all native finite graphs. -/
noncomputable def movingIndexedCohenConditionOrderIso (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value) :
    letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
    HullCondition S P.val.value ≃o CodedCondition (conditionSet (collapseElement e I)) := by
  letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
  letI := movingConditionPreorder e P
  exact (movingConditionOrderIso e P).trans
    (nativeIndexedCohenConditionOrderIso e hn I P hP)

@[simp] theorem movingIndexedCohenConditionOrderIso_val (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value)
    (p : HullCondition S P.val.value) :
    letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
    (movingIndexedCohenConditionOrderIso e hn I P hP p).val =
      collapseElement e (hullConditionElement p) := rfl


/-- Equality of the moved order with the canonical graph order on the proved
native condition object. -/
theorem movingIndexedCohenConditionPreorder_eq (hn : ∀ n, finiteOrdinal n ∈ S)
    (I P : S) (hP : P.val.value = conditionSet I.val.value) :
    letI := indexedCohenPreorderOfEq I.val.value P.val.value hP
    movingConditionPreorder e P = indexedCohenPreorderOfEq (collapseElement e I)
      (collapseElement e P) (collapseElement_indexedCohenConditionSet e hn I P hP) := by
  let := indexedCohenPreorderOfEq I.val.value P.val.value hP
  apply Preorder.ext
  intro p q
  change ((movingConditionEquiv e P).symm p).val ≤
    ((movingConditionEquiv e P).symm q).val ↔ _
  rw [indexedCohenPreorderOfEq_le_iff,indexedCohenPreorderOfEq_le_iff]
  have h := collapseElement_subset_iff e
    (hullConditionElement ((movingConditionEquiv e P).symm q))
    (hullConditionElement ((movingConditionEquiv e P).symm p))
  simpa only [movingConditionEquiv_symm_val,hullConditionElement_value] using h.symm


end IndexedCohen.Coding
end TuringJump.Models
