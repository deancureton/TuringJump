module

public import TuringJump.Models.Elementary.Basic

/-! # Elementary hulls for arbitrary countable expansions of membership

The additional predicates need not be definable in the membership reduct.
Both elementarity and closure are obtained from an actual expanded LS hull.
-/

@[expose] public section
namespace TuringJump.Models
open FirstOrder Cardinal

/-- Countably many binary function and ternary predicate symbols. -/
def membershipExpansionLanguage : Language where
  Functions n := {_k : ℕ // n = 2}
  Relations n := {_k : ℕ // n = 3}

abbrev expandedMembershipLanguage := membershipLanguage.sum membershipExpansionLanguage


instance : Countable expandedMembershipLanguage.Symbols := by
  unfold Language.Symbols expandedMembershipLanguage Language.sum membershipExpansionLanguage
  change Countable ((Σ n, membershipLanguage.Functions n ⊕ {_k : ℕ // n = 2}) ⊕
    (Σ n, membershipLanguage.Relations n ⊕ {_k : ℕ // n = 3}))
  infer_instance

/-- Interpret every supplied symbol by the actual ambient predicate or function. -/
@[instance_reducible] def membershipExpansionStructure
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    membershipExpansionLanguage.Structure SetUniverse where
  funMap {n} k v := ⟨f k.val (v ⟨0, by have := k.property; change n = _ at this; omega⟩).value (v ⟨1, by have := k.property; change n = _ at this; omega⟩).value⟩
  RelMap {n} k v := R k.val (v ⟨0, by have := k.property; change n = _ at this; omega⟩).value
    (v ⟨1, by have := k.property; change n = _ at this; omega⟩).value (v ⟨2, by have := k.property; change n = _ at this; omega⟩).value

section Reduct
-- Interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipExpansionLanguage.Structure SetUniverse]

/-- The membership reduct of an expanded elementary hull, with identical carrier. -/
def expandedMembershipReduct
    (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse) :
    membershipLanguage.ElementarySubstructure SetUniverse := by
  let U := (Language.LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).substructureReduct T.toSubstructure
  refine ⟨U, ?_⟩
  let : expandedMembershipLanguage.Structure U := T.inducedStructure
  let : (Language.LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).IsExpansionOn U :=
    { map_onFunction := fun g => isEmptyElim g
      map_onRelation := fun r v => by cases r; rfl }
  intro n φ x
  have h := T.subtype.map_formula
    ((Language.LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).onFormula φ) x
  have hU := (Language.LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).realize_onFormula (M := U) φ (v := x)
  have hM := (Language.LHom.sumInl : membershipLanguage →ᴸ expandedMembershipLanguage).realize_onFormula (M := SetUniverse) φ (v := Subtype.val ∘ x)
  exact hM.symm.trans (h.trans hU)


/-- The full expanded structure on the membership reduct's identical carrier. -/
@[instance_reducible] def expandedMembershipReductStructure
    (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse) :
    expandedMembershipLanguage.Structure (expandedMembershipReduct T) :=
  T.inducedStructure

/-- Full expanded elementarity, with arbitrary parameter index type. -/
theorem expandedMembershipReduct_map_formula
    (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
    {α : Type*} (φ : expandedMembershipLanguage.Formula α)
    (x : α → expandedMembershipReduct T) :
    let := expandedMembershipReductStructure T
    φ.Realize (fun a => (x a).val) ↔ φ.Realize x :=
  T.subtype.map_formula φ x

end Reduct


/-- The hull's function symbol evaluates to the actual supplied ambient function. -/
theorem expandedMembershipReduct_fun_value
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (n : ℕ) (x y : expandedMembershipReduct T),
      letI := expandedMembershipReductStructure T
      (Language.Structure.funMap (L := expandedMembershipLanguage)
        (Sum.inr (⟨n, rfl⟩ : membershipExpansionLanguage.Functions 2)) ![x, y]).val.value =
        f n x.val.value y.val.value := by
  intro T n x y
  rfl

/-- An actual expanded hull and its actual membership reduct, simultaneously.
The seed includes every original parameter, all finite ordinals, and omega. -/
theorem exists_countable_expandedMembershipHull
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)
    (p : Set ZFSet) (hp : p.Countable) :
    let := membershipExpansionStructure R f
    ∃ T : expandedMembershipLanguage.ElementarySubstructure SetUniverse,
      seed p ⊆ expandedMembershipReduct T ∧
      Cardinal.mk (expandedMembershipReduct T) = ℵ₀ ∧
      (expandedMembershipReduct T : Set SetUniverse).Countable ∧
      ∀ n (x y : expandedMembershipReduct T),
        SetUniverse.mk (f n x.val.value y.val.value) ∈ expandedMembershipReduct T := by
  let := membershipExpansionStructure R f
  have hs : (seed p).Countable :=
    (hp.image SetUniverse.mk |>.union (Set.countable_range finiteOrdinal)).union
      (Set.countable_singleton omega)
  have : Countable (seed p) := hs.to_subtype
  obtain ⟨T, hT, hc⟩ := expandedMembershipLanguage.exists_elementarySubstructure_card_eq
    (seed p) (ℵ₀ : Cardinal.{1}) le_rfl (by simp)
    (by
      rw [Cardinal.lift_aleph0, Cardinal.lift_le_aleph0]
      exact Cardinal.mk_le_aleph0) (by simp)
  have hc' : Cardinal.mk (expandedMembershipReduct T) = ℵ₀ := by
    change Cardinal.mk T = ℵ₀
    simpa using hc
  refine ⟨T, hT, hc', ?_, ?_⟩
  · let := countable_of_card_eq _ hc'
    exact Set.to_countable _
  · intro n x y
    exact T.toSubstructure.fun_mem
      (Sum.inr (⟨n, rfl⟩ : membershipExpansionLanguage.Functions 2))
      ![x.val, y.val] (by intro i; exact Fin.cases x.property (fun j => Fin.cases y.property (fun k => Fin.elim0 k) j) i)

end TuringJump.Models
