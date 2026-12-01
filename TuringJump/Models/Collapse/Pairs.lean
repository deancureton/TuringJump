module

import TuringJump.Models.Membership.Elementary

public import TuringJump.Models.Elementary.WellFounded

/-! Pair closure in actual elementary membership models, and preservation of
Kuratowski pairs by their constructed transitive collapse. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
set_option backward.isDefEq.respectTransparency false


theorem elementary_unorderedPair_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (x y : S) :
    SetUniverse.mk ({x.val.value, y.val.value} : ZFSet) ∈ S := by
  obtain ⟨p, hp⟩ := elementary_witness S (unorderedPairB 0 1 2) ![x,y]
    ⟨{x.val.value,y.val.value}⟩ ((unorderedPairB_realize _ _ _ _ _).mpr rfl)
  have hp' := (unorderedPairB_realize _ _ _ _ _).mp hp
  have he : p.val = SetUniverse.mk ({x.val.value,y.val.value} : ZFSet) :=
    SetUniverse.ext hp'
  exact he ▸ p.property

theorem elementary_pair_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (x y : S) :
    SetUniverse.mk (ZFSet.pair x.val.value y.val.value) ∈ S := by
  let a : S := ⟨⟨{x.val.value,x.val.value}⟩,elementary_unorderedPair_mem S x x⟩
  let b : S := ⟨⟨{x.val.value,y.val.value}⟩,elementary_unorderedPair_mem S x y⟩
  simpa only [a,b,ZFSet.pair,ZFSet.pair_eq_singleton] using
    elementary_unorderedPair_mem S a b

theorem elementary_pair_components_mem
    (S : membershipLanguage.ElementarySubstructure SetUniverse) (a b : ZFSet)
    (h : SetUniverse.mk (ZFSet.pair a b) ∈ S) :
    SetUniverse.mk a ∈ S ∧ SetUniverse.mk b ∈ S := by
  let p : S := ⟨⟨ZFSet.pair a b⟩,h⟩
  have hab : (pairGraphB (n := 3) 1 2 0).ex.Realize (default : Empty → SetUniverse)
      (Fin.snoc (fun i : Fin 1 => ( (![p] : Fin 1 → S) i).val) ⟨a⟩) := by
    rw [BoundedFormula.realize_ex]
    refine ⟨⟨b⟩, ?_⟩
    exact (pairGraphB_realize _ _ _ _ _).mpr rfl
  obtain ⟨x,hx⟩ := elementary_witness S (n := 1) (pairGraphB (n := 3) 1 2 0).ex ![p] ⟨a⟩ hab
  rw [BoundedFormula.realize_ex] at hx
  obtain ⟨z,hz⟩ := hx
  have hz' : (pairGraphB (n := 3) 1 2 0).Realize default
      (Fin.snoc (fun i => ((Fin.snoc ![p] x : Fin 2 → S) i).val) z) := by
    convert hz using 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨y,hy⟩ := elementary_witness S (n := 2) (pairGraphB (n := 3) 1 2 0)
    (Fin.snoc ![p] x) z hz'

  have he := ZFSet.pair_inj.mp ((pairGraphB_realize _ _ _ _ _).mp hy)
  exact ⟨(SetUniverse.ext he.1.symm) ▸ x.property,
    (SetUniverse.ext he.2.symm) ▸ y.property⟩

/-- Collapse commutes with an unordered pair already identified in the enumeration. -/
theorem modelCollapse_unorderedPair
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (i j k : ℕ) (hk : (e k).val.value = {(e i).val.value,(e j).val.value}) :
    modelCollapse e k = {modelCollapse e i,modelCollapse e j} := by
  apply ZFSet.ext
  intro x
  rw [mem_modelCollapse, ZFSet.mem_pair]
  constructor
  · rintro ⟨l,hl,rfl⟩
    have hl' : (e l).val.value = (e i).val.value ∨
        (e l).val.value = (e j).val.value := by
      simpa only [natRelation,hk,ZFSet.mem_pair] using hl
    rcases hl' with h | h
    · left
      exact congrArg (modelCollapse e) (e.injective (Subtype.ext (SetUniverse.ext h)))
    · right
      exact congrArg (modelCollapse e) (e.injective (Subtype.ext (SetUniverse.ext h)))
  · rintro (rfl | rfl)
    · exact ⟨i,by simp only [natRelation,hk,ZFSet.mem_pair]; exact Or.inl trivial,rfl⟩
    · exact ⟨j,by simp only [natRelation,hk,ZFSet.mem_pair]; exact Or.inr trivial,rfl⟩

/-- The actual collapse preserves Kuratowski ordered pairs. -/
theorem modelCollapse_pair
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (i j k : ℕ) (hk : (e k).val.value = ZFSet.pair (e i).val.value (e j).val.value) :
    modelCollapse e k = ZFSet.pair (modelCollapse e i) (modelCollapse e j) := by
  let a : S := ⟨⟨{(e i).val.value,(e i).val.value}⟩,
    elementary_unorderedPair_mem S (e i) (e i)⟩
  let b : S := ⟨⟨{(e i).val.value,(e j).val.value}⟩,
    elementary_unorderedPair_mem S (e i) (e j)⟩
  have ha : (e (e.symm a)).val.value = {(e i).val.value,(e i).val.value} := by simp [a]
  have hb : (e (e.symm b)).val.value = {(e i).val.value,(e j).val.value} := by simp [b]
  have hk' : (e k).val.value =
      {(e (e.symm a)).val.value,(e (e.symm b)).val.value} := by
    simpa only [ha,hb,ZFSet.pair,ZFSet.pair_eq_singleton] using hk
  rw [modelCollapse_unorderedPair e _ _ _ hk',
    modelCollapse_unorderedPair e _ _ _ ha,modelCollapse_unorderedPair e _ _ _ hb]
  simp only [ZFSet.pair,ZFSet.pair_eq_singleton]

end TuringJump.Models
