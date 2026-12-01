module

public import TuringJump.Models.IndexedCohen.CCC
public import TuringJump.Models.SetForcing.NiceRealNames

/-! Actual finite graph codes for Cohen forcing over any original set of indices.
No countability or ground-model membership assumption is imposed on the index set. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Models
universe u

noncomputable def bitCode (b : Bool) : ZFSet := (finiteOrdinal b.toNat).value

theorem bitCode_injective : Function.Injective bitCode := by
  intro a b h
  have he := finiteOrdinal_injective (SetUniverse.ext h)
  cases a <;> cases b <;> simp_all

noncomputable def entryCode {I : ZFSet} (x : I × Bool) : ZFSet :=
  ZFSet.pair x.1.val (bitCode x.2)

theorem entryCode_injective {I : ZFSet} : Function.Injective (entryCode (I := I)) := by
  intro a b h
  obtain ⟨hi,hb⟩ := ZFSet.pair_inj.mp h
  exact Prod.ext (Subtype.ext hi) (bitCode_injective hb)

noncomputable def code {I : ZFSet} (p : Condition I) : ZFSet :=
  ZFSet.range (fun x : p.graph => entryCode x.val)

@[simp] theorem mem_code {I : ZFSet} {p : Condition I} {z : ZFSet} :
    z ∈ code p ↔ ∃ x ∈ p.graph, entryCode x = z := by
  simp only [code, ZFSet.mem_range]
  constructor
  · rintro ⟨x,h⟩; exact ⟨x.val,x.property,h⟩
  · rintro ⟨x,hx,h⟩; exact ⟨⟨x,hx⟩,h⟩

@[simp] theorem entryCode_mem_code {I : ZFSet} {p : Condition I} {x : I × Bool} :
    entryCode x ∈ code p ↔ x ∈ p.graph := by
  rw [mem_code]
  constructor
  · rintro ⟨y,hy,he⟩; exact entryCode_injective he ▸ hy
  · intro h; exact ⟨x,h,rfl⟩

/-- Literal edge membership, using original coordinates and ordinal bits. -/
theorem pair_mem_code {I : ZFSet} (p : Condition I) (i b : ZFSet) :
    ZFSet.pair i b ∈ code p ↔
      ∃ j : I, ∃ c : Bool, j.val = i ∧ bitCode c = b ∧ p.Mem j c := by
  rw [mem_code]
  constructor
  · rintro ⟨⟨j,c⟩,h,he⟩
    obtain ⟨hj,hc⟩ := ZFSet.pair_inj.mp he
    exact ⟨j,c,hj,hc,h⟩
  · rintro ⟨j,c,rfl,rfl,h⟩; exact ⟨(j,c),h,rfl⟩

/-- Every code is genuinely finite as a set of actual ZF graph entries. -/
theorem finite_code {I : ZFSet} (p : Condition I) :
    {z : ZFSet | z ∈ code p}.Finite := by
  have he : {z : ZFSet | z ∈ code p} =
      Set.range (fun x : p.graph => entryCode x.val) := by
    ext z; simp only [Set.mem_ofPred_eq, code, ZFSet.mem_range, Set.mem_range]
  rw [he]
  exact Set.finite_range _

/-- The coded graph is functional on original ZF coordinates. -/
theorem code_functional {I : ZFSet} (p : Condition I) (i a b : ZFSet)
    (ha : ZFSet.pair i a ∈ code p) (hb : ZFSet.pair i b ∈ code p) : a = b := by
  obtain ⟨j,c,hj,hc,ha⟩ := (pair_mem_code p i a).mp ha
  obtain ⟨k,d,hk,hd,hb⟩ := (pair_mem_code p i b).mp hb
  have he : j = k := Subtype.ext (hj.trans hk.symm)
  subst k
  exact hc.symm.trans ((congrArg bitCode (p.functional j c d ha hb)).trans hd)

theorem code_subset_iff {I : ZFSet} {p q : Condition I} :
    code p ⊆ code q ↔ p.graph ⊆ q.graph := by
  constructor
  · intro h x hx; exact entryCode_mem_code.mp (h (entryCode_mem_code.mpr hx))
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := mem_code.mp hz
    exact entryCode_mem_code.mpr (h hx)

theorem code_injective {I : ZFSet} : Function.Injective (code (I := I)) := by
  intro p q h
  apply Condition.ext
  apply Finset.Subset.antisymm
  · exact code_subset_iff.mp (show code p ⊆ code q by rw [h])
  · exact code_subset_iff.mp (show code q ⊆ code p by rw [h])

instance conditionSmall (I : ZFSet.{u}) : Small.{u} (Condition I) :=
  small_of_injective (f := fun p : Condition I => (p.graph : Set (I × Bool)))
    (fun _ _ h => Condition.ext (Finset.coe_injective h))

noncomputable def conditionSet (I : ZFSet) : ZFSet := ZFSet.range (code (I := I))

noncomputable def equiv (I : ZFSet) : Condition I ≃ CodedCondition (conditionSet I) :=
  Equiv.ofBijective (fun p => ⟨code p, ZFSet.mem_range.mpr ⟨p,rfl⟩⟩)
    ⟨fun _ _ h => code_injective (congrArg CodedCondition.val h), by
      intro p
      obtain ⟨q,hq⟩ := ZFSet.mem_range.mp p.mem
      exact ⟨q,CodedCondition.ext hq⟩⟩

/-- The actual order compares the coded graphs by reverse inclusion. -/
noncomputable instance forcingPartialOrder (I : ZFSet) :
    PartialOrder (CodedCondition (conditionSet I)) where
  le p q := q.val ⊆ p.val
  le_refl _ := fun _ h => h
  le_trans _ _ _ h k := fun _ hz => h (k hz)
  le_antisymm _ _ h k := CodedCondition.ext (ZFSet.ext (fun _ => ⟨fun hz => k hz,fun hz => h hz⟩))

noncomputable def orderEquiv (I : ZFSet) : Condition I ≃o CodedCondition (conditionSet I) where
  toEquiv := equiv I
  map_rel_iff' := by
    intro p q
    exact code_subset_iff


/-- Exact membership in the original condition set: all and only finite
functional binary graphs on members of the original index set. -/
theorem mem_conditionSet {I z : ZFSet} :
    z ∈ conditionSet I ↔ ∃ p : Condition I, code p = z := ZFSet.mem_range

/-- Literal original graph order table, formed by Separation on the product. -/
noncomputable def orderTable (I : ZFSet) : ZFSet :=
  ZFSet.sep (fun z => ∃ p ∈ conditionSet I, ∃ q ∈ conditionSet I,
    z = ZFSet.pair p q ∧ q ⊆ p) (ZFSet.prod (conditionSet I) (conditionSet I))

@[simp] theorem mem_orderTable {I z : ZFSet} :
    z ∈ orderTable I ↔ ∃ p ∈ conditionSet I, ∃ q ∈ conditionSet I,
      z = ZFSet.pair p q ∧ q ⊆ p := by
  rw [orderTable, ZFSet.mem_sep]
  exact and_iff_right_of_imp (by
    rintro ⟨p,hp,q,hq,rfl,_⟩
    exact ZFSet.pair_mem_prod.mpr ⟨hp,hq⟩)


theorem orderTable_eq_forcingOrderTable (I : ZFSet) :
    orderTable I = SetForcing.forcingOrderTable (P := conditionSet I) := by
  ext z
  rw [mem_orderTable, SetForcing.forcingOrderTable, ZFSet.mem_sep]
  constructor
  · rintro ⟨p,hp,q,hq,rfl,h⟩
    exact ⟨ZFSet.pair_mem_prod.mpr ⟨hp,hq⟩,⟨p,hp⟩,⟨q,hq⟩,rfl,h⟩
  · rintro ⟨_,p,q,rfl,h⟩
    exact ⟨p.val,p.mem,q.val,q.mem,rfl,h⟩

/-- Compatibility is transported with actual common lower bounds. -/
theorem compatible_orderEquiv_iff (I : ZFSet) (p q : Condition I) :
    SetForcing.ConditionsCompatible (orderEquiv I p) (orderEquiv I q) ↔
      p.Compatible q := by
  constructor
  · rintro ⟨r,hp,hq⟩
    exact ⟨(orderEquiv I).symm r,
      by simpa using (orderEquiv I).symm.monotone hp,
      by simpa using (orderEquiv I).symm.monotone hq⟩
  · rintro ⟨r,hp,hq⟩
    exact ⟨orderEquiv I r,(orderEquiv I).monotone hp,(orderEquiv I).monotone hq⟩

/-- Actual forcing CCC for every original index set, including uncountable sets. -/
theorem forcingCCC (I : ZFSet) : SetForcing.ForcingCCC (conditionSet I) := by
  intro A hA
  let B : Set (Condition I) := (orderEquiv I) ⁻¹' A
  have hB : B.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q) := by
    intro p hp q hq hne hc
    apply hA hp hq (fun he => hne ((orderEquiv I).injective he))
    exact (compatible_orderEquiv_iff I p q).mpr hc
  have hc := countable_of_pairwise_incompatible hB
  have he : (orderEquiv I) '' B = A := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; exact hq
    · intro hp
      exact ⟨(orderEquiv I).symm p, by simpa [B] using hp,
        (orderEquiv I).apply_symm_apply p⟩
  rw [← he]
  exact hc.image _



end TuringJump.Models.IndexedCohen.Coding
