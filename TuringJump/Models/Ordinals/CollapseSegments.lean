module

import TuringJump.Models.Membership.Elementary

public import TuringJump.Models.Ordinals.SurjectionCollapse

/-! Actual ordinal initial segments of the elementary membership collapse. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded

/-- Ordinalhood is transported by the literal ordinal formula. -/
theorem collapseElement_isOrdinal
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) (hO : O.val.value.IsOrdinal) : (collapseElement e O).IsOrdinal := by
  have h : (ordinalFormula (0 : Fin 1)).Realize (fun _ => O.val) := by
    rw [ordinalFormula_semantics (fun x y : SetUniverse => x.value ∈ y.value)
      (fun _ => Iff.rfl)]
    obtain ⟨ht, hm⟩ := ZFSet.isOrdinal_iff_forall_mem_isTransitive.mp hO
    exact ⟨fun x hx y hy => ht _ hx hy,
      fun x hx y hy z hz => hm _ hx _ hy hz⟩
  have hc := (collapseElement_map_formula e (ordinalFormula (0 : Fin 1))
    (fun _ => O)).mp h
  exact (ordinalFormula_absolute (transitiveModelSet_transitive e) (0 : Fin 1)
    (fun _ => collapseElementEquiv e O)).mp hc

theorem collapseElement_toZFSet_rank
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) (hO : O.val.value.IsOrdinal) :
    (collapseElement e O).rank.toZFSet = collapseElement e O :=
  (collapseElement_isOrdinal e O hO).toZFSet_rank_eq

/-- Only the original ordinal members actually retained in the hull. -/
abbrev retainedOrdinalSegment
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (α : Ordinal) :=
  {a : Ordinal // a < α ∧ SetUniverse.mk a.toZFSet ∈ S}

noncomputable def retainedOrdinalHull
    {S : membershipLanguage.ElementarySubstructure SetUniverse} {α : Ordinal}
    (a : retainedOrdinalSegment S α) : S := ⟨⟨a.val.toZFSet⟩, a.property.2⟩


theorem retained_rank_lt_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    {α : Ordinal} (a b : retainedOrdinalSegment S α) :
    (collapseElement e (retainedOrdinalHull a)).rank <
      (collapseElement e (retainedOrdinalHull b)).rank ↔ a < b := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff,
    collapseElement_toZFSet_rank e (retainedOrdinalHull a) (ZFSet.isOrdinal_toZFSet a.val),
    collapseElement_toZFSet_rank e (retainedOrdinalHull b) (ZFSet.isOrdinal_toZFSet b.val),
    collapseElement_mem_iff]
  exact Ordinal.toZFSet_mem_toZFSet_iff

/-- The actual rank map is an order isomorphism onto the entire collapsed ordinal. -/
noncomputable def retainedOrdinalSegmentOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) {α : Ordinal} (hO : O.val.value = α.toZFSet) :
    retainedOrdinalSegment S α ≃o Set.Iio (collapseElement e O).rank := by
  let f : retainedOrdinalSegment S α → Set.Iio (collapseElement e O).rank := fun a =>
    ⟨(collapseElement e (retainedOrdinalHull a)).rank, by
      change (collapseElement e (retainedOrdinalHull a)).rank < (collapseElement e O).rank
      rw [← Ordinal.toZFSet_mem_toZFSet_iff,
        collapseElement_toZFSet_rank e (retainedOrdinalHull a) (ZFSet.isOrdinal_toZFSet a.val),
        collapseElement_toZFSet_rank e O (hO ▸ ZFSet.isOrdinal_toZFSet α),
        collapseElement_mem_iff, hO]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr a.property.1⟩
  have hf : StrictMono f := fun a b h => (retained_rank_lt_iff e a b).mpr h
  apply OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hf)
  intro b
  have hb : b.val.toZFSet ∈ collapseElement e O := by
    have hh := Ordinal.toZFSet_mem_toZFSet_iff.mpr b.property
    exact Eq.mp (congrArg (fun z : ZFSet => b.val.toZFSet ∈ z)
      (collapseElement_toZFSet_rank e O (hO ▸ ZFSet.isOrdinal_toZFSet α))) hh
  obtain ⟨y, hy, he⟩ := (mem_collapseElement e O b.val.toZFSet).mp hb
  rw [hO] at hy
  obtain ⟨a, ha, hay⟩ := Ordinal.mem_toZFSet_iff.mp hy
  let a' : retainedOrdinalSegment S α := ⟨a, ha, by
    have hv : SetUniverse.mk a.toZFSet = y.val := SetUniverse.ext hay
    exact hv ▸ y.property⟩
  refine ⟨a', Subtype.ext ?_⟩
  have hh : retainedOrdinalHull a' = y := Subtype.ext (SetUniverse.ext hay)
  change (collapseElement e (retainedOrdinalHull a')).rank = b.val
  rw [hh, he, Ordinal.rank_toZFSet]


theorem elementary_ordinal_successor_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (P : S)
    {α : Ordinal} (hP : P.val.value = α.toZFSet) :
    SetUniverse.mk (α + 1).toZFSet ∈ S := by
  obtain ⟨Q, hQ⟩ := elementary_witness S (successorB 0 1) ![P]
    ⟨(α + 1).toZFSet⟩ ((successorB_realize _ _ _ _).mpr (by simp [Fin.snoc, hP]))
  have he := (successorB_realize _ _ _ _).mp hQ
  have hv : Q.val = SetUniverse.mk (α + 1).toZFSet := SetUniverse.ext (by simpa [Fin.snoc, hP] using he)
  exact hv ▸ Q.property

theorem elementary_ordinal_predecessor_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (O : S)
    {α : Ordinal} (hO : O.val.value = (α + 1).toZFSet) :
    SetUniverse.mk α.toZFSet ∈ S := by
  obtain ⟨P, hP⟩ := elementary_witness S (successorB 1 0) ![O]
    ⟨α.toZFSet⟩ ((successorB_realize _ _ _ _).mpr (by simp [Fin.snoc, hO]))
  have he := (successorB_realize _ _ _ _).mp hP
  simp only [Fin.snoc] at he
  have hi : Function.Injective (fun x : ZFSet => insert x x) := by
    intro x y h
    change insert x x = insert y y at h
    by_contra hn
    have hx : x ∈ y := (ZFSet.mem_insert_iff.mp (by rw [← h]; simp)).resolve_left hn
    have hy : y ∈ x := (ZFSet.mem_insert_iff.mp (by rw [h]; simp)).resolve_left (Ne.symm hn)
    exact ZFSet.mem_asymm hx hy
  have hv : P.val = SetUniverse.mk α.toZFSet := SetUniverse.ext (hi (he.symm.trans (by simp [hO])))
  exact hv ▸ P.property

theorem collapseElement_ordinal_zero
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) (hO : O.val.value = (0 : Ordinal).toZFSet) :
    collapseElement e O = (0 : Ordinal).toZFSet := by
  apply ZFSet.ext
  intro z
  simp only [Ordinal.toZFSet_zero, ZFSet.notMem_empty, iff_false]
  intro hz
  obtain ⟨y, hy, _⟩ := (mem_collapseElement e O z).mp hz
  simp [hO] at hy

theorem collapseElement_ordinal_successor
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O P : S) {α : Ordinal}
    (hO : O.val.value = (α + 1).toZFSet) (hP : P.val.value = α.toZFSet) :
    collapseElement e O = ((collapseElement e P).rank + 1).toZFSet := by
  rw [Ordinal.toZFSet_add_one,
    collapseElement_toZFSet_rank e P (hP ▸ ZFSet.isOrdinal_toZFSet α)]
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hO, Ordinal.toZFSet_add_one, ZFSet.mem_insert_iff] at hy
    rcases hy with hy | hy
    · exact Or.inl (congrArg (collapseElement e) (Subtype.ext (SetUniverse.ext (hy.trans hP.symm))))
    · exact Or.inr ((collapseElement_mem_iff e y P).mpr (hP ▸ hy))
  · rintro (rfl | hz)
    · exact ⟨P, by simp [hO, hP], rfl⟩
    · obtain ⟨y, hy, he⟩ := (mem_collapseElement e P z).mp hz
      exact ⟨y, by rw [hO, Ordinal.toZFSet_add_one]; exact ZFSet.mem_insert_iff.mpr (Or.inr (hP ▸ hy)), he⟩

/-- The predecessor needed for the native successor equation is constructed
from the retained successor itself. -/
theorem collapseElement_ordinal_successor_rank
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) {α : Ordinal} (hO : O.val.value = (α + 1).toZFSet) :
    (collapseElement e O).rank =
      (collapseElement e ⟨⟨α.toZFSet⟩, elementary_ordinal_predecessor_mem S O hO⟩).rank + 1 := by
  have h := collapseElement_ordinal_successor e O
    ⟨⟨α.toZFSet⟩, elementary_ordinal_predecessor_mem S O hO⟩ hO rfl
  simpa using congrArg ZFSet.rank h

theorem elementary_ordinal_zero_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) :
    SetUniverse.mk (0 : Ordinal).toZFSet ∈ S := by
  obtain ⟨Z, hZ⟩ := elementary_witness S (emptyB 0) (fun i : Fin 0 => i.elim0)
    ⟨∅⟩ ((emptyB_realize _ _ _).mpr (by simp [Fin.snoc]))
  have he := (emptyB_realize _ _ _).mp hZ
  have hv : Z.val = SetUniverse.mk (0 : Ordinal).toZFSet :=
    SetUniverse.ext (by simpa [Fin.snoc] using he)
  exact hv ▸ Z.property

/-- A native limit remains a native limit, even when only some of its members
are retained. Successor closure of the hull supplies the required witnesses. -/
theorem collapseElement_ordinal_limit
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) {α : Ordinal} (hO : O.val.value = α.toZFSet)
    (hα : Order.IsSuccLimit α) : Order.IsSuccLimit (collapseElement e O).rank := by
  let f := retainedOrdinalSegmentOrderIso e O hO
  rw [Ordinal.isSuccLimit_iff]
  constructor
  · have hz : 0 < α := bot_lt_iff_ne_bot.mpr hα.ne_bot
    let z : retainedOrdinalSegment S α := ⟨0, hz, elementary_ordinal_zero_mem S⟩
    exact ne_of_gt (lt_of_le_of_lt (bot_le (a := (f z).val)) (f z).property)
  · rw [Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    intro b hb
    let a := f.symm ⟨b, hb⟩
    let c : retainedOrdinalSegment S α := ⟨a.val + 1, hα.succ_lt a.property.1,
      elementary_ordinal_successor_mem S (retainedOrdinalHull a) rfl⟩
    refine ⟨(f c).val, ?_, (f c).property⟩
    have hac : a < c := by change a.val < a.val + 1; exact lt_add_one _
    have hh := f.strictMono hac
    have he : (f a).val = b := congrArg Subtype.val (f.apply_symm_apply ⟨b, hb⟩)
    exact he ▸ hh

@[simp] theorem retainedOrdinalSegmentOrderIso_apply
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (O : S) {α : Ordinal} (hO : O.val.value = α.toZFSet)
    (a : retainedOrdinalSegment S α) :
    (retainedOrdinalSegmentOrderIso e O hO a).val =
      (collapseElement e (retainedOrdinalHull a)).rank := rfl

end TuringJump.Models


