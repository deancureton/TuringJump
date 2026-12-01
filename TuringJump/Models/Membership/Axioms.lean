module

public import TuringJump.Models.Elementary.Basic
public import Mathlib.Tactic.FinCases

/-! # Actual first-order set-existence schemas in the membership universe

These are proved in the constructed ambient universe and inherited by its
elementary submodels. These schemas alone do not constitute a complete ZFC theory or
the source fragment T.
-/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

def memFormula {α : Type} (x y : α) : membershipLanguage.Formula α :=
  (Term.var (Sum.inl x)).le (Term.var (Sum.inl y))

theorem realize_memFormula {α : Type} (x y : α) (w : α → SetUniverse) :
    (memFormula x y).Realize w ↔ (w x).value ∈ (w y).value := Iff.rfl

/-- A separation instance for an arbitrary actual first-order formula. -/
noncomputable def separationFormula {α : Type}
    (φ : membershipLanguage.Formula (α ⊕ Unit)) (a : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).iff
    (memFormula (Sum.inr ()) (Sum.inl (Sum.inl a)) ⊓
      φ.relabel (Sum.elim (fun x => Sum.inl (Sum.inl x)) (fun _ => Sum.inr ())))).iAlls Unit
    |>.iExs Unit

theorem realize_separationFormula {α : Type}
    (φ : membershipLanguage.Formula (α ⊕ Unit)) (a : α) (w : α → SetUniverse) :
    (separationFormula φ a).Realize w := by
  simp only [separationFormula,Formula.realize_iExs,Formula.realize_iAlls,
    Formula.realize_iff,Formula.realize_inf,realize_memFormula,Formula.realize_relabel]
  let p (x : ZFSet) := φ.Realize (Sum.elim w (fun _ => SetUniverse.mk x))
  refine ⟨fun _ => SetUniverse.mk (ZFSet.sep p (w a).value),?_⟩
  intro x
  have hv :
      Sum.elim (Sum.elim w (fun _ : Unit => SetUniverse.mk (ZFSet.sep p (w a).value))) x ∘
        Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun _ : Unit => Sum.inr ()) =
      Sum.elim w (fun _ : Unit => x ()) := by
    funext i
    cases i <;> rfl
  rw [hv]
  exact ZFSet.mem_sep


/-- Replacement is constructed even for an arbitrary external relation whose
outputs are unique on the given set. The first-order instances follow below. -/
theorem replacement_property (R : SetUniverse → SetUniverse → Prop) (a : SetUniverse)
    (h : ∀ x, x.value ∈ a.value → ∃! y, R x y) :
    ∃ b : SetUniverse, ∀ y, y.value ∈ b.value ↔
      ∃ x, x.value ∈ a.value ∧ R x y := by
  classical
  let F (x : ZFSet) : ZFSet :=
    if hx : x ∈ a.value then (Classical.choose (h ⟨x⟩ hx).exists).value else ∅
  let _ : ZFSet.Definable₁ F := Classical.allZFSetDefinable _
  refine ⟨⟨ZFSet.image F a.value⟩,?_⟩
  intro y
  rw [ZFSet.mem_image]
  constructor
  · rintro ⟨x,hx,hxy⟩
    refine ⟨⟨x⟩,hx,?_⟩
    have hR := Classical.choose_spec (h ⟨x⟩ hx).exists
    have he : (Classical.choose (h ⟨x⟩ hx).exists) = y := by
      apply SetUniverse.ext
      simpa only [F,dite_eq_left hx] using hxy
    exact he ▸ hR
  · rintro ⟨x,hx,hR⟩
    refine ⟨x.value,hx,?_⟩
    have he : y = Classical.choose (h ⟨x.value⟩ hx).exists :=
      ExistsUnique.unique (h ⟨x.value⟩ hx) hR
        (Classical.choose_spec (h ⟨x.value⟩ hx).exists)
    simp only [F,dite_eq_left hx,he]

noncomputable def binaryInstance {α β : Type}
    (φ : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β) :
    membershipLanguage.Formula β :=
  φ.relabel (Sum.elim p ![x,y])

theorem realize_binaryInstance {α β : Type}
    (φ : membershipLanguage.Formula (α ⊕ Fin 2)) (p : α → β) (x y : β)
    (w : β → SetUniverse) :
    (binaryInstance φ p x y).Realize w ↔
      φ.Realize (Sum.elim (w ∘ p) ![w x,w y]) := by
  rw [binaryInstance,Formula.realize_relabel]
  have h : w ∘ Sum.elim p ![x,y] = Sum.elim (w ∘ p) ![w x,w y] := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [h]

noncomputable def replacementFormula {α : Type}
    (φ : membershipLanguage.Formula (α ⊕ Fin 2)) (a : α) : membershipLanguage.Formula α :=
  let hypothesis : membershipLanguage.Formula α :=
    ((memFormula (Sum.inr ()) (Sum.inl a)).imp
      ((binaryInstance φ (Sum.inl ∘ Sum.inl)
        (Sum.inl (Sum.inr ())) (Sum.inr ())).iExsUnique Unit)).iAlls Unit
  let conclusion : membershipLanguage.Formula α :=
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inr ()))).iff
      ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inl a))) ⊓
        binaryInstance φ (Sum.inl ∘ Sum.inl ∘ Sum.inl)
          (Sum.inr ()) (Sum.inl (Sum.inr ()))).iExs Unit)).iAlls Unit |>.iExs Unit
  hypothesis.imp conclusion


theorem realize_replacementFormula {α : Type}
    (φ : membershipLanguage.Formula (α ⊕ Fin 2)) (a : α) (w : α → SetUniverse) :
    (replacementFormula φ a).Realize w := by
  simp only [replacementFormula,Formula.realize_imp,Formula.realize_iAlls,
    Formula.realize_iExsUnique,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iff,realize_memFormula,realize_binaryInstance]
  let R (x y : SetUniverse) := φ.Realize (Sum.elim w ![x,y])
  change (∀ x : Unit → SetUniverse, (x ()).value ∈ (w a).value →
    ∃! y : Unit → SetUniverse, R (x ()) (y ())) →
    ∃ b : Unit → SetUniverse, ∀ y : Unit → SetUniverse,
      (y ()).value ∈ (b ()).value ↔
        ∃ x : Unit → SetUniverse, (x ()).value ∈ (w a).value ∧ R (x ()) (y ())
  intro h
  have hr : ∀ x, x.value ∈ (w a).value → ∃! y, R x y :=
    fun x hx => ((Equiv.funUnique Unit _).existsUnique_congr_right).mp (h (fun _ => x) hx)
  obtain ⟨b,hb⟩ := replacement_property R (w a) hr
  refine ⟨fun _ => b,?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx,hR⟩ := (hb (y ())).mp hy
    exact ⟨fun _ => x,hx,hR⟩
  · rintro ⟨x,hx,hR⟩
    exact (hb (y ())).mpr ⟨x (),hx,hR⟩


theorem memFormula_semantics {M : Type*} {R : M → M → Prop}
    [membershipLanguage.Structure M]
    (hR : ∀ a : Fin 2 → M,
      Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {α : Type} (x y : α) (v : α → M) :
    (memFormula x y).Realize v ↔ R (v x) (v y) := hR _

end TuringJump.Models
