module

public import TuringJump.Models.Elementary.WellFounded

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

theorem memB_realize_actual {N : ZFSet} {n : Nat} (x y : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (memB x y).Realize u v ↔ (v x).val.value ∈ (v y).val.value := Iff.rfl

theorem eqB_realize_actual {N : ZFSet} {n : Nat} (x y : Fin n)
    (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (eqB x y).Realize u v ↔ v x = v y := Iff.rfl

theorem emptyB_realize_actual {N : ZFSet} (hN : N.IsTransitive) {n : Nat}
    (a : Fin n) (v : Fin n → membershipSetStructure N) (u : Empty → membershipSetStructure N) :
    (emptyB a).Realize u v ↔ (v a).val.value = ∅ := by
  simp only [emptyB, BoundedFormula.realize_all, BoundedFormula.realize_not, memB_realize_actual, Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ z : membershipSetStructure N, z.val.value ∉ (v a).val.value) ↔ _
  constructor
  · intro h
    exact (ZFSet.eq_empty _).mpr (fun z hz => h ⟨⟨z⟩, hN _ (v a).property hz⟩ hz)
  · intro h z
    rw [h]
    exact ZFSet.notMem_empty _

theorem unorderedPairB_realize_actual {N : ZFSet} (hN : N.IsTransitive) {n : Nat}
    (x y p : Fin n) (v : Fin n → membershipSetStructure N)
    (u : Empty → membershipSetStructure N) :
    (unorderedPairB x y p).Realize u v ↔
      (v p).val.value = {(v x).val.value, (v y).val.value} := by
  simp only [unorderedPairB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, memB_realize_actual, eqB_realize_actual,
    Fin.snoc_last, Fin.snoc_castSucc]
  change (∀ z : membershipSetStructure N, z.val.value ∈ (v p).val.value ↔
    z = v x ∨ z = v y) ↔ _
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_pair]
    constructor
    · intro hz
      rcases (h ⟨⟨z⟩, hN _ (v p).property hz⟩).mp hz with he | he
      · exact Or.inl (congrArg (fun t => t.val.value) he)
      · exact Or.inr (congrArg (fun t => t.val.value) he)
    · rintro (rfl | rfl)
      · exact (h (v x)).mpr (Or.inl rfl)
      · exact (h (v y)).mpr (Or.inr rfl)
  · intro h z
    rw [h, ZFSet.mem_pair]
    simp only [Subtype.ext_iff, SetUniverse.ext_iff]

theorem pairGraphB_realize_actual {N : ZFSet} (hN : N.IsTransitive) {n : Nat}
    (x y p : Fin n) (v : Fin n → membershipSetStructure N)
    (u : Empty → membershipSetStructure N) :
    (pairGraphB x y p).Realize u v ↔
      (v p).val.value = ZFSet.pair (v x).val.value (v y).val.value := by
  simp only [pairGraphB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    unorderedPairB_realize_actual hN, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s,d,⟨hs,hd⟩,hp⟩
    simpa only [hs, hd, ZFSet.pair, ZFSet.pair_eq_singleton] using hp
  · intro h
    have hs : ({(v x).val.value, (v x).val.value} : ZFSet) ∈ N := by
      apply hN _ (v p).property
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inl (ZFSet.pair_eq_singleton _)
    have hd : ({(v x).val.value, (v y).val.value} : ZFSet) ∈ N := by
      apply hN _ (v p).property
      rw [h, ZFSet.pair, ZFSet.mem_pair]
      exact Or.inr rfl
    refine ⟨⟨⟨{(v x).val.value, (v x).val.value}⟩,hs⟩,
      ⟨⟨{(v x).val.value, (v y).val.value}⟩,hd⟩,⟨rfl,rfl⟩,?_⟩
    simpa only [ZFSet.pair, ZFSet.pair_eq_singleton] using h

theorem selectionB_realize_actual {N : ZFSet} (hN : N.IsTransitive) {n : Nat}
    (f x y : Fin n) (v : Fin n → membershipSetStructure N)
    (u : Empty → membershipSetStructure N) :
    (selectionB f x y).Realize u v ↔
      ZFSet.pair (v x).val.value (v y).val.value ∈ (v f).val.value := by
  simp only [selectionB, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    pairGraphB_realize_actual hN, memB_realize_actual, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ p : membershipSetStructure N, p.val.value ∈ (v f).val.value ∧
    p.val.value = ZFSet.pair (v x).val.value (v y).val.value) ↔ _
  constructor
  · rintro ⟨p,hp,he⟩
    exact he ▸ hp
  · intro h
    exact ⟨⟨⟨_⟩,hN _ (v f).property h⟩,h,rfl⟩

/-- Exact decoding of the original literal Choice sentence on any transitive carrier. -/
theorem realize_choiceSentence_iff_actual_choice {N : ZFSet} (hN : N.IsTransitive) :
    (membershipSetStructure N ⊨ choiceSentence) ↔
      ∀ A ∈ N, (∀ X ∈ A, X ≠ ∅) → ∃ c ∈ N,
        (∀ X ∈ A, ∃ y, y ∈ X ∧ ZFSet.pair X y ∈ c ∧
          ∀ z, ZFSet.pair X z ∈ c → z = y) ∧
        (∀ p ∈ c, ∃ X y, X ∈ A ∧ y ∈ X ∧ p = ZFSet.pair X y) := by
  simp only [choiceSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, emptyB_realize_actual hN, selectionB_realize_actual hN,
    pairGraphB_realize_actual hN, eqB_realize_actual, memB_realize_actual]
  constructor
  · intro h A hA ha
    let a : membershipSetStructure N := ⟨⟨A⟩,hA⟩
    obtain ⟨c,hc,hp⟩ := h a (fun X hX => ha X.val.value hX)
    refine ⟨c.val.value,c.property,?_,?_⟩
    · intro X hX
      let x : membershipSetStructure N := ⟨⟨X⟩,hN _ hA hX⟩
      obtain ⟨y,⟨hy,hxy⟩,hu⟩ := hc x hX
      refine ⟨y.val.value,hy,hxy,?_⟩
      intro z hz
      have hzN : z ∈ N := by
        have hpN := hN _ c.property hz
        have hdN : ({X,z} : ZFSet) ∈ N := hN _ hpN (by
          simp only [ZFSet.pair, ZFSet.mem_pair]; exact Or.inr trivial)
        exact hN _ hdN (by simp only [ZFSet.mem_pair]; exact Or.inr trivial)
      exact congrArg (fun t => t.val.value) (hu ⟨⟨z⟩,hzN⟩ hz)
    · intro p hp'
      obtain ⟨X,y,⟨hX,hy⟩,he⟩ := hp ⟨⟨p⟩,hN _ c.property hp'⟩ hp'
      exact ⟨X.val.value,y.val.value,hX,hy,he⟩
  · intro h a ha
    have hA : ∀ X ∈ a.val.value, X ≠ ∅ := fun X hX =>
      ha ⟨⟨X⟩,hN _ a.property hX⟩ hX
    obtain ⟨c,hc,hf,hp⟩ := h a.val.value a.property hA
    refine ⟨⟨⟨c⟩,hc⟩,?_,?_⟩
    · intro X hX
      obtain ⟨y,hy,hxy,hu⟩ := hf X.val.value hX
      refine ⟨⟨⟨y⟩,hN _ X.property hy⟩,⟨hy,hxy⟩,?_⟩
      intro z hz
      apply Subtype.ext
      exact SetUniverse.ext (hu z.val.value hz)
    · intro p hp'
      obtain ⟨X,y,hX,hy,he⟩ := hp p.val.value hp'
      have hXN := hN _ a.property hX
      exact ⟨⟨⟨X⟩,hXN⟩,⟨⟨y⟩,hN _ hXN hy⟩,⟨hX,hy⟩,he⟩

theorem pairObjectFormula_model {N : ZFSet} (hN : N.IsTransitive) {α : Type}
    (x y p : α) (v : α → membershipSetStructure N) :
    (pairObjectFormula x y p).Realize v ↔
      (v p).val.value = ZFSet.pair (v x).val.value (v y).val.value := by
  rw [pairObjectFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  exact pairGraphB_realize_actual hN _ _ _ _ _

theorem selectionFormula_model {M : ZFSet} (hM : M.IsTransitive)
    {α : Type} (g x y : α) (v : α → membershipSetStructure M) :
    (selectionFormula g x y).Realize v ↔
      ZFSet.pair (v x).val.value (v y).val.value ∈ (v g).val.value := by
  rw [selectionFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula,
    selectionB_realize_actual hM]
  rfl

end TuringJump.Models
