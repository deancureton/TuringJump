module

public import Mathlib.Data.Finset.Image

/-! Actual finite binary partial functions on an arbitrary index type.
The forcing order is reverse graph inclusion. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen
universe u v

structure Condition (ι : Type u) where
  graph : Finset (ι × Bool)
  functional : ∀ i a b, (i, a) ∈ graph → (i, b) ∈ graph → a = b

namespace Condition
variable {ι : Type u} {κ : Type v}

@[ext] theorem ext {p q : Condition ι} (h : p.graph = q.graph) : p = q := by
  cases p; cases q; cases h; rfl

def Mem (p : Condition ι) (i : ι) (b : Bool) : Prop := (i, b) ∈ p.graph

noncomputable def support (p : Condition ι) : Finset ι := by
  classical
  exact p.graph.image Prod.fst

@[simp] theorem mem_support {p : Condition ι} {i : ι} :
    i ∈ p.support ↔ ∃ b, p.Mem i b := by
  classical
  simp only [support, Finset.mem_image, Mem]
  constructor
  · rintro ⟨⟨j,b⟩, h, rfl⟩; exact ⟨b,h⟩
  · rintro ⟨b,h⟩; exact ⟨(i,b),h,rfl⟩

instance : PartialOrder (Condition ι) where
  le p q := q.graph ⊆ p.graph
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h h' := Finset.Subset.trans h' h
  le_antisymm _ _ h h' := ext (Finset.Subset.antisymm h' h)

theorem le_iff {p q : Condition ι} : p ≤ q ↔ ∀ i b, q.Mem i b → p.Mem i b := by
  constructor
  · intro h i b; exact @h (i,b)
  · intro h ⟨i,b⟩; exact h i b

def empty : Condition ι := ⟨∅, by simp⟩
instance : OrderTop (Condition ι) where
  top := empty
  le_top _ := Finset.empty_subset _

@[simp] theorem graph_top : (⊤ : Condition ι).graph = ∅ := rfl

def Agree (p q : Condition ι) : Prop :=
  ∀ i a b, p.Mem i a → q.Mem i b → a = b

def Compatible (p q : Condition ι) : Prop := ∃ r, r ≤ p ∧ r ≤ q

noncomputable def union (p q : Condition ι) (h : p.Agree q) : Condition ι := by
  classical
  refine ⟨p.graph ∪ q.graph, ?_⟩
  intro i a b ha hb
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb
  · exact p.functional i a b ha hb
  · exact h i a b ha hb
  · exact (h i b a hb ha).symm
  · exact q.functional i a b ha hb

@[simp] theorem mem_union {p q : Condition ι} {h : p.Agree q} {i : ι} {b : Bool} :
    (union p q h).Mem i b ↔ p.Mem i b ∨ q.Mem i b := by
  classical
  exact Finset.mem_union

theorem union_le_left (p q : Condition ι) (h : p.Agree q) : union p q h ≤ p := by
  classical
  intro x hx; exact Finset.mem_union.mpr (Or.inl hx)

theorem union_le_right (p q : Condition ι) (h : p.Agree q) : union p q h ≤ q := by
  classical
  intro x hx; exact Finset.mem_union.mpr (Or.inr hx)

theorem compatible_iff_agree {p q : Condition ι} : p.Compatible q ↔ p.Agree q := by
  constructor
  · rintro ⟨r,hp,hq⟩ i a b ha hb
    exact r.functional i a b (hp ha) (hq hb)
  · intro h; exact ⟨union p q h, union_le_left p q h, union_le_right p q h⟩

/-- Restriction retains precisely the assignments with index in an arbitrary set. -/
noncomputable def restrict (S : Set ι) (p : Condition ι) : Condition S := by
  classical
  let g := p.graph.filter (fun x => x.1 ∈ S)
  exact ⟨g.attach.image (fun x => ((⟨x.val.1, (Finset.mem_filter.mp (show x.val ∈ p.graph.filter (fun z => z.1 ∈ S) from x.property)).2⟩ : S),
    x.val.2)), by
      intro i a b ha hb
      simp only [Finset.mem_image, Finset.mem_attach, true_and] at ha hb
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      have hx' : x.val = (i.val,a) := by simpa using congrArg (fun z : S × Bool => (z.1.val,z.2)) hx
      have hy' : y.val = (i.val,b) := by simpa using congrArg (fun z : S × Bool => (z.1.val,z.2)) hy
      exact p.functional i.val a b (hx' ▸ (Finset.mem_filter.mp x.property).1)
        (hy' ▸ (Finset.mem_filter.mp y.property).1)⟩

@[simp] theorem mem_restrict {S : Set ι} {p : Condition ι} {i : S} {b : Bool} :
    (restrict S p).Mem i b ↔ p.Mem i.val b := by
  classical
  simp only [restrict, Mem, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨x,hx⟩
    have h : x.val = (i.val,b) := by
      simpa using congrArg (fun z : S × Bool => (z.1.val,z.2)) hx
    exact h ▸ (Finset.mem_filter.mp x.property).1
  · intro h
    exact ⟨⟨(i.val,b), Finset.mem_filter.mpr ⟨h,i.property⟩⟩, rfl⟩

/-- Rename coordinates along an injection, retaining the actual finite graph. -/
noncomputable def map (f : ι ↪ κ) (p : Condition ι) : Condition κ := by
  classical
  refine ⟨p.graph.image (fun x => (f x.1, x.2)), ?_⟩
  intro i a b ha hb
  obtain ⟨⟨j,c⟩,hj,he⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨k,d⟩,hk,hf⟩ := Finset.mem_image.mp hb
  have hjk : j = k := f.injective ((congrArg Prod.fst he).trans
    (congrArg Prod.fst hf).symm)
  cases hjk
  exact (congrArg Prod.snd he).symm.trans
    ((p.functional j c d hj hk).trans (congrArg Prod.snd hf))

@[simp] theorem mem_map {f : ι ↪ κ} {p : Condition ι} {i : κ} {b : Bool} :
    (map f p).Mem i b ↔ ∃ j, f j = i ∧ p.Mem j b := by
  classical
  simp only [map, Mem, Finset.mem_image]
  constructor
  · rintro ⟨⟨j,c⟩,h,he⟩
    cases (congrArg Prod.snd he)
    exact ⟨j,congrArg Prod.fst he,h⟩
  · rintro ⟨j,hj,h⟩; exact ⟨(j,b),h,by simp [hj]⟩

theorem map_mono (f : ι ↪ κ) {p q : Condition ι} (h : p ≤ q) : map f p ≤ map f q := by
  rw [le_iff] at h ⊢
  intro i b hb
  obtain ⟨j,hj,hb⟩ := mem_map.mp hb
  exact mem_map.mpr ⟨j,hj,h j b hb⟩

theorem restrict_mono (S : Set ι) {p q : Condition ι} (h : p ≤ q) :
    restrict S p ≤ restrict S q := by
  rw [le_iff] at h ⊢
  intro i b hb
  exact mem_restrict.mpr (h i.val b (mem_restrict.mp hb))


end Condition
end TuringJump.Models.IndexedCohen
