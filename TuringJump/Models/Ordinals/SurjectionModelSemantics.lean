module

public import TuringJump.Models.Ordinals.SurjectionSyntax
public import TuringJump.Coding.Membership.TransitiveWellFoundedRank

/-! Absolute semantics of the original finite ordinal-surjection formulas. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.TransitiveWellFounded Coding.AbstractMembershipPairs

private theorem memB_model {M : ZFSet} {n : ℕ} (x y : Fin n)
    (v : Fin n → ModelElement M) (u : Empty → ModelElement M) :
    (memB x y).Realize u v ↔ modelMem (v x) (v y) := Iff.rfl

private theorem eqB_model {M : ZFSet} {n : ℕ} (x y : Fin n)
    (v : Fin n → ModelElement M) (u : Empty → ModelElement M) :
    (eqB x y).Realize u v ↔ v x = v y := Iff.rfl

private theorem unorderedPairB_model {M : ZFSet} (hM : M.IsTransitive)
    {n : ℕ} (x y p : Fin n) (v : Fin n → ModelElement M)
    (u : Empty → ModelElement M) :
    (unorderedPairB x y p).Realize u v ↔
      (v p).val.value = {(v x).val.value, (v y).val.value} := by
  rw [← unorderedPair_absolute hM]
  simp only [unorderedPairB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, memB_model, eqB_model, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

private theorem pairGraphB_model {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {n : ℕ} (x y p : Fin n) (v : Fin n → ModelElement M)
    (u : Empty → ModelElement M) :
    (pairGraphB x y p).Realize u v ↔
      (v p).val.value = ZFSet.pair (v x).val.value (v y).val.value := by
  simp only [pairGraphB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPairB_model hM, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s,d,⟨hs,hd⟩,hp⟩
    simpa only [hs,hd,ZFSet.pair,ZFSet.pair_eq_singleton] using hp
  · intro h
    refine ⟨⟨⟨{(v x).val.value,(v x).val.value}⟩,
      transitiveModel_unorderedPair_mem hM ht (v x).property (v x).property⟩,
      ⟨⟨{(v x).val.value,(v y).val.value}⟩,
      transitiveModel_unorderedPair_mem hM ht (v x).property (v y).property⟩,
      ⟨rfl,rfl⟩,?_⟩
    simpa only [ZFSet.pair,ZFSet.pair_eq_singleton] using h

private theorem selectionB_model {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {n : ℕ} (f x y : Fin n) (v : Fin n → ModelElement M)
    (u : Empty → ModelElement M) :
    (selectionB f x y).Realize u v ↔
      ZFSet.pair (v x).val.value (v y).val.value ∈ (v f).val.value := by
  simp only [selectionB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    memB_model, pairGraphB_model hM ht, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨p,hp,he⟩
    exact he ▸ hp
  · intro h
    exact ⟨⟨⟨ZFSet.pair (v x).val.value (v y).val.value⟩,
      transitiveModel_pair_mem hM ht (v x).property (v y).property⟩,h,rfl⟩

theorem surjectionGraphB_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (v : Fin 3 → ModelElement M) (u : Empty → ModelElement M) :
    surjectionGraphB.Realize u v ↔
      IsSurjectionGraph (v 0).val.value (v 1).val.value (v 2).val.value := by
  simp only [surjectionGraphB, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, memB_model, pairGraphB_model hM ht,
    selectionB_model hM ht, eqB_model]
  constructor
  · rintro ⟨hn,ht,hs⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,he⟩ := hn ⟨⟨p⟩,hM _ (v 2).property hp⟩ hp
      exact ⟨x.val.value,hx,y.val.value,hy,he⟩
    · intro x hx
      obtain ⟨y,⟨hy,hg⟩,hu⟩ := ht ⟨⟨x⟩,hM _ (v 0).property hx⟩ hx
      refine ⟨y.val.value,⟨hy,hg⟩,?_⟩
      intro z hz
      exact congrArg (fun t => t.val.value) (hu ⟨⟨z⟩,hM _ (v 1).property hz.1⟩ hz)
    · intro y hy
      obtain ⟨x,hx,hg⟩ := hs ⟨⟨y⟩,hM _ (v 1).property hy⟩ hy
      exact ⟨x.val.value,hx,hg⟩
  · rintro ⟨hn,ht,hs⟩
    refine ⟨?_,?_,?_⟩
    · intro p hp
      obtain ⟨x,hx,y,hy,he⟩ := hn p.val.value hp
      exact ⟨⟨⟨x⟩,hM _ (v 0).property hx⟩,hx,
        ⟨⟨y⟩,hM _ (v 1).property hy⟩,hy,he⟩
    · intro x hx
      obtain ⟨y,hy,hu⟩ := ht x.val.value hx
      refine ⟨⟨⟨y⟩,hM _ (v 1).property hy.1⟩,hy,?_⟩
      intro z hz
      apply Subtype.ext
      exact SetUniverse.ext (hu z.val.value hz)
    · intro y hy
      obtain ⟨x,hx,hg⟩ := hs y.val.value hy
      exact ⟨⟨⟨x⟩,hM _ (v 0).property hx⟩,hx,hg⟩

theorem surjectionGraphFormula_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {α : Type} (δ B g : α) (v : α → ModelElement M) :
    (surjectionGraphFormula δ B g).Realize v ↔
      IsSurjectionGraph (v δ).val.value (v B).val.value (v g).val.value := by
  rw [surjectionGraphFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact surjectionGraphB_absolute hM ht _ _

theorem ordinalSurjectionFormula_absolute {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    {α : Type} (δ B g : α) (v : α → ModelElement M) :
    (ordinalSurjectionFormula δ B g).Realize v ↔
      (v δ).val.value.IsOrdinal ∧
        IsSurjectionGraph (v δ).val.value (v B).val.value (v g).val.value := by
  simp only [ordinalSurjectionFormula, Formula.realize_inf,
    ordinalFormula_absolute hM, surjectionGraphFormula_absolute hM ht]

end TuringJump.Models
