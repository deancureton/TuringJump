module

public import TuringJump.Models.Cohen.AtomicHullClauses

/-! Exact retention of actual atomic dense predicates in an expanded elementary
hull. Only existential name witnesses are restricted; conditions remain original. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder FirstOrder.Language

/-- Variables are p, sigma, tau, P, O, rho, r. The negative tail quantifies
over every condition below p, using relation 1 for actual membership forcing. -/
def denseWitnessTail (positive : Bool) :
    expandedMembershipLanguage.BoundedFormula Empty 7 :=
  if positive then clauseRel 0 0 1 5 else
    ((clauseMem 7 3).imp ((clausePairMem 4 7 0).imp
      (clauseRel 1 7 5 2).not)).all

/-- A finite literal active-entry formula. Positive mode uses an entry in tau
and forced equality to sigma. Negative mode uses an entry in sigma and
permanent nonmembership in tau. -/
def denseWitnessClause (positive : Bool) :
    expandedMembershipLanguage.BoundedFormula Empty 5 :=
  ((clauseMem 6 3 ⊓ (clausePairMem (if positive then 2 else 1) 5 6 ⊓
    (clausePairMem 4 0 6 ⊓ denseWitnessTail positive))).ex).ex

def denseWitnessFormula (positive : Bool) : expandedMembershipLanguage.Formula (Fin 5) :=
  (denseWitnessClause positive).toFormula.relabel (Sum.elim Empty.elim id)

theorem denseWitnessFormula_realize {A : Type*}
    [expandedMembershipLanguage.Structure A] (positive : Bool) (v : Fin 5 → A) :
    (denseWitnessFormula positive).Realize v ↔
      (denseWitnessClause positive).Realize Empty.elim v := by
  simp only [denseWitnessFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) = (Empty.elim : Empty → A) :=
    funext fun i => Empty.elim i
  rw [he]
  rfl


section Interpretations
variable (R : ℕ → ZFSet → ZFSet → ZFSet → Prop)
    (f : ℕ → ZFSet → ZFSet → ZFSet)

theorem denseWitnessClause_realize (positive : Bool) (v : Fin 5 → SetUniverse) :
    letI := membershipExpansionStructure R f
    (denseWitnessClause positive).Realize Empty.elim v ↔
    ∃ rho r : SetUniverse, r.value ∈ (v 3).value ∧
      ZFSet.pair rho.value r.value ∈ (if positive then (v 2).value else (v 1).value) ∧
      ZFSet.pair (v 0).value r.value ∈ (v 4).value ∧
      (if positive then R 0 (v 0).value (v 1).value rho.value else
        ∀ q : SetUniverse, q.value ∈ (v 3).value →
          ZFSet.pair q.value (v 0).value ∈ (v 4).value →
          ¬ R 1 q.value rho.value (v 2).value) := by
  let := membershipExpansionStructure R f
  cases positive <;>
    simp only [denseWitnessClause, denseWitnessTail, Bool.false_eq_true, ↓reduceIte,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      clauseMem_realize, clausePairMem_realize, clauseRel_realize] <;> rfl

theorem hull_denseWitnessClause_realize (positive : Bool) :
    letI := membershipExpansionStructure R f
    ∀ (T : expandedMembershipLanguage.ElementarySubstructure SetUniverse)
      (v : Fin 5 → expandedMembershipReduct T),
    letI := expandedMembershipReductStructure T
    (denseWitnessClause positive).Realize Empty.elim v ↔
    ∃ rho r : expandedMembershipReduct T, r.val.value ∈ (v 3).val.value ∧
      ZFSet.pair rho.val.value r.val.value ∈
        (if positive then (v 2).val.value else (v 1).val.value) ∧
      ZFSet.pair (v 0).val.value r.val.value ∈ (v 4).val.value ∧
      (if positive then R 0 (v 0).val.value (v 1).val.value rho.val.value else
        ∀ q : expandedMembershipReduct T, q.val.value ∈ (v 3).val.value →
          ZFSet.pair q.val.value (v 0).val.value ∈ (v 4).val.value →
          ¬ R 1 q.val.value rho.val.value (v 2).val.value) := by
  let := membershipExpansionStructure R f
  intro T v
  let := expandedMembershipReductStructure T
  cases positive <;>
    simp only [denseWitnessClause, denseWitnessTail, Bool.false_eq_true, ↓reduceIte,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      hull_clauseMem_realize, hull_clausePairMem_realize, hull_clauseRel_realize] <;> rfl
end Interpretations


end TuringJump.Models.CodedCohen
