module

public import TuringJump.Models.Elementary.Chain

/-! # Elementary membership models closed under actual set functions

Iterate downward Löwenheim–Skolem, adjoining all values of the supplied
countable family at each successor stage. The elementary chain union is closed
under the actual ambient functions, without a definability hypothesis.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

private abbrev CountableFunctionModel :=
  {S : membershipLanguage.ElementarySubstructure SetUniverse //
    (S : Set SetUniverse).Countable}

private theorem exists_functionModel (p : Set ZFSet) (hp : p.Countable) :
    ∃ S : CountableFunctionModel, seed p ⊆ S.val := by
  obtain ⟨S, hs, hc⟩ := exists_countable_elementarySubmodel p hp
  exact ⟨⟨S, (countable_of_card_eq S hc).to_set⟩, hs⟩

private noncomputable def functionModel (p : Set ZFSet) (hp : p.Countable) :
    CountableFunctionModel := Classical.choose (exists_functionModel p hp)

private theorem functionModel_contains (p : Set ZFSet) (hp : p.Countable) :
    seed p ⊆ (functionModel p hp).val :=
  Classical.choose_spec (exists_functionModel p hp)

private def functionParameters (f : ℕ → ZFSet → ZFSet → ZFSet)
    (S : CountableFunctionModel) : Set ZFSet :=
  SetUniverse.value '' (S.val : Set SetUniverse) ∪
    ⋃ n, Set.image2 (fun x y : SetUniverse => f n x.value y.value)
      (S.val : Set SetUniverse) (S.val : Set SetUniverse)

private theorem functionParameters_countable (f : ℕ → ZFSet → ZFSet → ZFSet)
    (S : CountableFunctionModel) : (functionParameters f S).Countable :=
  (S.property.image _).union
    (Set.countable_iUnion (fun _ => S.property.image2 S.property _))

private noncomputable def functionNext (f : ℕ → ZFSet → ZFSet → ZFSet)
    (S : CountableFunctionModel) : CountableFunctionModel :=
  functionModel (functionParameters f S) (functionParameters_countable f S)

private theorem functionNext_ge (f : ℕ → ZFSet → ZFSet → ZFSet)
    (S : CountableFunctionModel) : S.val ≤ (functionNext f S).val := by
  intro x hx
  exact functionModel_contains _ _
    (parameters_mem_seed (Or.inl ⟨x, hx, rfl⟩))

private theorem functionNext_closed (f : ℕ → ZFSet → ZFSet → ZFSet)
    (S : CountableFunctionModel) (n : ℕ) (x y : S.val) :
    SetUniverse.mk (f n x.val.value y.val.value) ∈ (functionNext f S).val := by
  apply functionModel_contains _ _
  apply parameters_mem_seed
  exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨x.val, x.property, y.val, y.property, rfl⟩⟩)

private noncomputable def functionStage (p : Set ZFSet) (hp : p.Countable)
    (f : ℕ → ZFSet → ZFSet → ZFSet) : ℕ → CountableFunctionModel
  | 0 => functionModel p hp
  | n + 1 => functionNext f (functionStage p hp f n)

private theorem functionStage_mono (p : Set ZFSet) (hp : p.Countable)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    Monotone (fun n => (functionStage p hp f n).val) :=
  monotone_nat_of_le_succ (fun n => functionNext_ge f (functionStage p hp f n))

/-- An actual countable elementary membership model containing the original
parameters and closed under every supplied total binary set function. -/
theorem exists_countable_function_closed_elementarySubmodel
    (p : Set ZFSet) (hp : p.Countable) (f : ℕ → ZFSet → ZFSet → ZFSet) :
    ∃ S : membershipLanguage.ElementarySubstructure SetUniverse,
      seed p ⊆ S ∧ (S : Set SetUniverse).Countable ∧
      ∀ n (x y : S), SetUniverse.mk (f n x.val.value y.val.value) ∈ S := by
  let stages := fun n => (functionStage p hp f n).val
  have hm : Monotone stages := functionStage_mono p hp f
  let S := elementaryChainUnion stages hm
  have hs (n) : stages n ≤ S := stage_le_elementaryChainUnion stages hm n
  refine ⟨S, ?_, elementaryChainUnion_countable stages hm
    (fun n => (functionStage p hp f n).property), ?_⟩
  · exact fun x hx => hs 0 (functionModel_contains p hp hx)
  · intro n x y
    obtain ⟨i, hi⟩ := x.property
    obtain ⟨j, hj⟩ := y.property
    let k := max i j
    have hx : x.val ∈ stages k := hm (Nat.le_max_left i j) hi
    have hy : y.val ∈ stages k := hm (Nat.le_max_right i j) hj
    exact hs (k + 1) (functionNext_closed f (functionStage p hp f k) n ⟨x.val, hx⟩ ⟨y.val, hy⟩)


end TuringJump.Models
