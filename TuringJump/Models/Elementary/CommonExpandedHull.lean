module

public import TuringJump.Models.Elementary.ExpandedHull

/-! One actual elementary hull for three supplied predicate interpretations.
The mixed interpretation multiplexes predicates, while retaining exactly the
same binary function symbols, original parameters and membership carrier. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder

def mixedMembershipPredicates
    (R : Fin 3 → ℕ → ZFSet → ZFSet → ZFSet → Prop) (k : ℕ) :
    ZFSet → ZFSet → ZFSet → Prop :=
  R ⟨k % 3,Nat.mod_lt _ (by decide)⟩ (k / 3)

@[simp] theorem mixedMembershipPredicates_encode
    (R : Fin 3 → ℕ → ZFSet → ZFSet → ZFSet → Prop) (i : Fin 3) (k : ℕ) :
    mixedMembershipPredicates R (3*k+i.val) = R i k := by
  have hr : (3*k+i.val) % 3 = i.val := by omega
  have hd : (3*k+i.val) / 3 = k := by omega
  simp only [mixedMembershipPredicates,hr,hd]

/-- Membership and all functions are fixed; only the supplied predicates move. -/
def membershipFactorLanguageMap (i : Fin 3) :
    expandedMembershipLanguage →ᴸ expandedMembershipLanguage where
  onFunction := fun {_n} g => g
  onRelation := fun {_n} r => match r with
    | Sum.inl r => Sum.inl r
    | Sum.inr k => Sum.inr ⟨3*k.val+i.val,k.property⟩

@[instance_reducible] def commonExpandedInterpretation
    (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) : expandedMembershipLanguage.Structure SetUniverse := by
  let := membershipExpansionStructure R f
  infer_instance

theorem membershipFactor_isExpansion
    (R : Fin 3 → ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) (i : Fin 3) :
    @Language.LHom.IsExpansionOn expandedMembershipLanguage expandedMembershipLanguage
      (membershipFactorLanguageMap i) SetUniverse
      (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (mixedMembershipPredicates R) f) := by
  refine @Language.LHom.IsExpansionOn.mk expandedMembershipLanguage expandedMembershipLanguage
    (membershipFactorLanguageMap i) SetUniverse
    (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (mixedMembershipPredicates R) f)
    ?_ ?_
  · intro n g x
    rfl
  · intro n r x
    cases r with
    | inl r => rfl
    | inr k =>
      change mixedMembershipPredicates R (3*k.val+i.val) _ _ _ = R i k.val _ _ _
      rw [mixedMembershipPredicates_encode]

/-- An actual elementary hull remains elementary in the language reduct.
This proof transfers literal formulas through the same original structures. -/
def elementaryHullReduct {L L' : Language} {M : Type*}
    [L.Structure M] [L'.Structure M] (φ : L →ᴸ L') [φ.IsExpansionOn M]
    (T : L'.ElementarySubstructure M) : L.ElementarySubstructure M := by
  let U := φ.substructureReduct T.toSubstructure
  refine ⟨U,?_⟩
  let : L'.Structure U := T.inducedStructure
  let : φ.IsExpansionOn U :=
    { map_onFunction := fun g x => Subtype.ext (φ.map_onFunction g (Subtype.val ∘ x))
      map_onRelation := fun r x => φ.map_onRelation r (Subtype.val ∘ x) }
  intro n ψ x
  have h := T.subtype.map_formula (φ.onFormula ψ) x
  have hU := φ.realize_onFormula (M := U) ψ (v := x)
  have hM := φ.realize_onFormula (M := M) ψ (v := Subtype.val ∘ x)
  exact hM.symm.trans (h.trans hU)

/-- The same mixed hull, viewed in the exact original i-th interpretation. -/
def commonFactorHull
    (R : Fin 3 → ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) (i : Fin 3) :
    letI := membershipExpansionStructure (mixedMembershipPredicates R) f
    expandedMembershipLanguage.ElementarySubstructure SetUniverse →
      letI := membershipExpansionStructure (R i) f
      expandedMembershipLanguage.ElementarySubstructure SetUniverse := by
  exact @elementaryHullReduct expandedMembershipLanguage expandedMembershipLanguage SetUniverse
    (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (mixedMembershipPredicates R) f)
    (membershipFactorLanguageMap i) (membershipFactor_isExpansion R f i)


end TuringJump.Models
