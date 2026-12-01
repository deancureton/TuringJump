module

public import TuringJump.Models.Elementary.WellFounded
public import Mathlib.Order.PFilter

/-! Actual generic filters for the dense subsets coded in a countable model.
The order is supplied on the original condition set. Density is evaluated in
that order; absoluteness of any internal presentation is a separate obligation.
The construction reuses Mathlib's Rasiowa–Sikorski lemma. -/

@[expose] public section
namespace TuringJump.Models

/-- Original set-coded conditions, with their forcing order kept separate from
the ambient subset order on ZF sets. -/
@[ext] structure CodedCondition (P : ZFSet) where
  val : ZFSet
  mem : val ∈ P

/-- Density in the forcing convention: smaller conditions are stronger. -/
def CodedDense (P : ZFSet) [Preorder (CodedCondition P)] (D : ZFSet) : Prop :=
  ∀ p : CodedCondition P, ∃ q : CodedCondition P, q ≤ p ∧ q.val ∈ D

/-- Meet every actual dense set whose code belongs to the countable model,
while retaining any original starting condition. No generic filter is assumed. -/
theorem exists_countable_model_generic (M P : ZFSet) [Preorder (CodedCondition P)]
    (hM : {x : ZFSet | x ∈ M}.Countable) (p : CodedCondition P) :
    ∃ G : Order.PFilter (CodedCondition P), p ∈ G ∧
      ∀ D ∈ M, CodedDense P D → ∃ q : CodedCondition P, q ∈ G ∧ q.val ∈ D := by
  classical
  let I := {D : ZFSet // D ∈ M ∧ CodedDense P D}
  have hI : {D : ZFSet | D ∈ M ∧ CodedDense P D}.Countable := hM.mono (fun _ h => h.1)
  let : Countable I := hI.to_subtype
  let : Encodable I := Encodable.ofCountable I
  let dualOrder := @OrderDual.instPreorder (CodedCondition P) ‹Preorder (CodedCondition P)›
  let Ds : I → @Order.Cofinal (CodedCondition P)ᵒᵈ dualOrder := fun i =>
    { carrier := {q | (OrderDual.ofDual q).val ∈ i.val}
      isCofinal := fun q => by
        obtain ⟨r,hr,hrD⟩ := i.property.2 (OrderDual.ofDual q)
        refine ⟨OrderDual.toDual r,hrD,?_⟩
        change r ≤ OrderDual.ofDual q
        exact hr }
  let G : Order.PFilter (CodedCondition P) := ⟨@Order.idealOfCofinals (CodedCondition P)ᵒᵈ dualOrder (OrderDual.toDual p) I _ Ds⟩
  refine ⟨G,@Order.mem_idealOfCofinals (CodedCondition P)ᵒᵈ dualOrder (OrderDual.toDual p) I _ Ds,?_⟩
  intro D hDM hD
  obtain ⟨q,hqD,hqG⟩ := @Order.cofinal_meets_idealOfCofinals (CodedCondition P)ᵒᵈ dualOrder
    (OrderDual.toDual p) I _ Ds (⟨D,hDM,hD⟩ : I)
  exact ⟨q,hqG,hqD⟩

/-- The filter as an actual small ZF set of original condition codes. -/
noncomputable def genericFilterSet (P : ZFSet) [Preorder (CodedCondition P)] (G : Order.PFilter (CodedCondition P)) : ZFSet :=
  ZFSet.sep (fun x => ∃ q : CodedCondition P, q ∈ G ∧ q.val = x) P

@[simp] theorem mem_genericFilterSet (P : ZFSet) [Preorder (CodedCondition P)] (G : Order.PFilter (CodedCondition P))
    (x : ZFSet) : x ∈ genericFilterSet P G ↔ ∃ q : CodedCondition P, q ∈ G ∧ q.val = x := by
  rw [genericFilterSet,ZFSet.mem_sep]
  refine ⟨fun h => h.2,?_⟩
  rintro ⟨q,hq,hqx⟩
  exact ⟨hqx ▸ q.mem,q,hq,hqx⟩

theorem genericFilterSet_subset (P : ZFSet) [Preorder (CodedCondition P)] (G : Order.PFilter (CodedCondition P)) :
    genericFilterSet P G ⊆ P := ZFSet.sep_subset


/-- Add any original countable family of actual dense requirements to all the
dense sets coded in the countable model. The extra sets need not belong to M. -/
theorem exists_countable_model_generic_with_requirements
    (M P : ZFSet) [Preorder (CodedCondition P)]
    (hM : {x : ZFSet | x ∈ M}.Countable)
    (C : Set ZFSet) (hC : C.Countable) (hD : ∀ D ∈ C, CodedDense P D)
    (p : CodedCondition P) :
    ∃ G : Order.PFilter (CodedCondition P), p ∈ G ∧
      (∀ D ∈ M, CodedDense P D → ∃ q : CodedCondition P, q ∈ G ∧ q.val ∈ D) ∧
      ∀ D ∈ C, ∃ q : CodedCondition P, q ∈ G ∧ q.val ∈ D := by
  let : Countable C := hC.to_subtype
  let B : ZFSet := M ∪ ZFSet.range (fun D : C => D.val)
  have hB : {x : ZFSet | x ∈ B}.Countable := by
    refine (hM.union hC).mono ?_
    intro x hx
    rcases ZFSet.mem_union.mp hx with hx | hx
    · exact Or.inl hx
    · obtain ⟨D,he⟩ := ZFSet.mem_range.mp hx
      exact Or.inr (he ▸ D.property)
  obtain ⟨G,hp,hG⟩ := exists_countable_model_generic B P hB p
  refine ⟨G,hp,?_,?_⟩
  · intro D hDM hd
    exact hG D (ZFSet.mem_union.mpr (Or.inl hDM)) hd
  · intro D hDC
    exact hG D (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_range.mpr ⟨⟨D,hDC⟩,rfl⟩))) (hD D hDC)

end TuringJump.Models
