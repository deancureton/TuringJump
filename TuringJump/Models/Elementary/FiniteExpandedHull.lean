module

public import TuringJump.Models.Elementary.CommonExpandedHull

/-! One actual elementary hull for a positive finite family of supplied predicate interpretations.
The mixed interpretation multiplexes predicates, while retaining exactly the
same binary function symbols, original parameters and membership carrier. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder

def finiteMixedMembershipPredicates {n : ℕ}
    (R : Fin (n+1) → ℕ → ZFSet → ZFSet → ZFSet → Prop) (k : ℕ) :
    ZFSet → ZFSet → ZFSet → Prop :=
  R ⟨k % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩ (k / (n+1))

@[simp] theorem finiteMixedMembershipPredicates_encode {n : ℕ}
    (R : Fin (n+1) → ℕ → ZFSet → ZFSet → ZFSet → Prop) (i : Fin (n+1)) (k : ℕ) :
    finiteMixedMembershipPredicates R ((n+1)*k+i.val) = R i k := by
  have hr : ((n+1)*k+i.val) % (n+1) = i.val := by simp [Nat.add_mod,Nat.mod_eq_of_lt i.isLt]
  have hd : ((n+1)*k+i.val) / (n+1) = k := by
    simp [Nat.add_div,Nat.div_eq_of_lt i.isLt]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))
  simp only [finiteMixedMembershipPredicates,hr,hd]

/-- Membership and all functions are fixed; only the supplied predicates move. -/
def finiteMembershipFactorLanguageMap {n : ℕ} (i : Fin (n+1)) :
    expandedMembershipLanguage →ᴸ expandedMembershipLanguage where
  onFunction := fun {_n} g => g
  onRelation := fun {_n} r => match r with
    | Sum.inl r => Sum.inl r
    | Sum.inr k => Sum.inr ⟨(n+1)*k.val+i.val,k.property⟩

theorem finiteMembershipFactor_isExpansion {n : ℕ}
    (R : Fin (n+1) → ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) (i : Fin (n+1)) :
    @Language.LHom.IsExpansionOn expandedMembershipLanguage expandedMembershipLanguage
      (finiteMembershipFactorLanguageMap i) SetUniverse
      (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (finiteMixedMembershipPredicates R) f) := by
  refine @Language.LHom.IsExpansionOn.mk expandedMembershipLanguage expandedMembershipLanguage
    (finiteMembershipFactorLanguageMap i) SetUniverse
    (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (finiteMixedMembershipPredicates R) f)
    ?_ ?_
  · intro arity g x
    rfl
  · intro arity r x
    cases r with
    | inl r => rfl
    | inr k =>
      change finiteMixedMembershipPredicates R ((n+1)*k.val+i.val) _ _ _ = R i k.val _ _ _
      rw [finiteMixedMembershipPredicates_encode]

/-- The same mixed hull, viewed in the exact original i-th interpretation. -/
def finiteCommonFactorHull {n : ℕ}
    (R : Fin (n+1) → ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet) (i : Fin (n+1)) :
    letI := membershipExpansionStructure (finiteMixedMembershipPredicates R) f
    expandedMembershipLanguage.ElementarySubstructure SetUniverse →
      letI := membershipExpansionStructure (R i) f
      expandedMembershipLanguage.ElementarySubstructure SetUniverse := by
  exact @elementaryHullReduct expandedMembershipLanguage expandedMembershipLanguage SetUniverse
    (commonExpandedInterpretation (R i) f) (commonExpandedInterpretation (finiteMixedMembershipPredicates R) f)
    (finiteMembershipFactorLanguageMap i) (finiteMembershipFactor_isExpansion R f i)


end TuringJump.Models
