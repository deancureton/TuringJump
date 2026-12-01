module

public import Mathlib.SetTheory.ZFC.Basic

/-! # The collapse of a small well-founded extensional relation

The map is constructed by well-founded recursion, with no assumed collapse data.
Its range is an actual transitive ZF set. Extensionality makes the map injective.
-/

@[expose] public section
namespace TuringJump.Models

universe u
variable {α : Type u} {r : α → α → Prop}

/-- The set of recursively collapsed predecessors. -/
noncomputable def wellFoundedCollapse (h : WellFounded r) : α → ZFSet.{u} :=
  h.fix fun a previous => ZFSet.range fun b : {b // r b a} => previous b.1 b.2

theorem wellFoundedCollapse_eq (h : WellFounded r) (a : α) :
    wellFoundedCollapse h a =
      ZFSet.range (fun b : {b // r b a} => wellFoundedCollapse h b.1) := by
  exact h.fix_eq _ a

@[simp] theorem mem_wellFoundedCollapse (h : WellFounded r) (a : α) (x : ZFSet.{u}) :
    x ∈ wellFoundedCollapse h a ↔ ∃ b, r b a ∧ wellFoundedCollapse h b = x := by
  rw [wellFoundedCollapse_eq, ZFSet.mem_range]
  exact ⟨fun ⟨b, hb⟩ => ⟨b.1, b.2, hb⟩, fun ⟨b, hb, hx⟩ => ⟨⟨b, hb⟩, hx⟩⟩

/-- Extensionality of the original relation makes its actual collapse injective. -/
theorem wellFoundedCollapse_injective (h : WellFounded r)
    (hext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b) :
    Function.Injective (wellFoundedCollapse h) := by
  intro a
  induction a using h.induction with
  | h a ih =>
    intro b hab
    apply hext a b
    intro x
    constructor
    · intro hxa
      have hx : wellFoundedCollapse h x ∈ wellFoundedCollapse h b := by
        rw [← hab]
        exact (mem_wellFoundedCollapse h a _).2 ⟨x, hxa, rfl⟩
      obtain ⟨y, hyb, hyx⟩ := (mem_wellFoundedCollapse h b _).1 hx
      have hxy : x = y := ih x hxa hyx.symm
      simpa [hxy] using hyb
    · intro hxb
      have hx : wellFoundedCollapse h x ∈ wellFoundedCollapse h a := by
        rw [hab]
        exact (mem_wellFoundedCollapse h b _).2 ⟨x, hxb, rfl⟩
      obtain ⟨y, hya, hyx⟩ := (mem_wellFoundedCollapse h a _).1 hx
      have hyx' : y = x := ih y hya hyx
      simpa [hyx'] using hya

@[simp] theorem wellFoundedCollapse_mem_iff (h : WellFounded r)
    (hext : ∀ a b, (∀ x, r x a ↔ r x b) → a = b) (a b : α) :
    wellFoundedCollapse h a ∈ wellFoundedCollapse h b ↔ r a b := by
  constructor
  · intro hab
    obtain ⟨c, hcb, hca⟩ := (mem_wellFoundedCollapse h b _).1 hab
    exact (wellFoundedCollapse_injective h hext hca) ▸ hcb
  · intro hab
    exact (mem_wellFoundedCollapse h b _).2 ⟨a, hab, rfl⟩

/-- The entire image of the collapse, as a small ZF set. -/
noncomputable def collapseRange (h : WellFounded r) : ZFSet.{u} :=
  ZFSet.range (wellFoundedCollapse h)

@[simp] theorem mem_collapseRange (h : WellFounded r) (x : ZFSet.{u}) :
    x ∈ collapseRange h ↔ ∃ a, wellFoundedCollapse h a = x :=
  ZFSet.mem_range

/-- Transitivity does not require extensionality. -/
theorem collapseRange_transitive (h : WellFounded r) :
    ∀ x ∈ collapseRange h, ∀ y ∈ x, y ∈ collapseRange h := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := (mem_collapseRange h x).1 hx
  obtain ⟨b, _, rfl⟩ := (mem_wellFoundedCollapse h a y).1 hy
  exact (mem_collapseRange h _).2 ⟨b, rfl⟩

end TuringJump.Models
