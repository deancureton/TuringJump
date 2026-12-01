module

public import TuringJump.Models.SetForcing.LogicalDense
public import TuringJump.Models.Cohen.LogicalCountable

/-! Actual logical requirements for arbitrary set-coded preorders, using the
existing finite formula coding rather than duplicating syntax. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Indices consist of actual formulas, original name valuations, and, for
counterexamples, a condition that forces the negated universal. -/
abbrev LogicalRequirementIndex (M : ZFSet) :=
  (Σ n, TuringJump.Models.CodedCohen.Formula n × (Fin n → M)) ⊕
    {t : Σ n, TuringJump.Models.CodedCohen.Formula (n + 1) × (Fin n → M) × CodedCondition P //
      Forces {x | x ∈ M} (.neg (.all t.2.1)) (fun i => (t.2.2.1 i).val) t.2.2.2}

noncomputable def logicalRequirement (M : ZFSet) : LogicalRequirementIndex (P := P) M → ZFSet
  | .inl t => logicalDecision (P := P) {x | x ∈ M} t.2.1 (fun i => (t.2.2 i).val)
  | .inr t => allCounterexampleDense {x | x ∈ M} t.val.2.1
      (fun i => (t.val.2.2.1 i).val) t.val.2.2.2

noncomputable def logicalRequirementSet (M : ZFSet) : Set ZFSet :=
  Set.range (logicalRequirement (P := P) M)

theorem logicalRequirement_dense (M : ZFSet) (i : LogicalRequirementIndex (P := P) M) :
    CodedDense P (logicalRequirement (P := P) M i) := by
  cases i with
  | inl t => exact logicalDecision_dense _ _ _
  | inr t => exact allCounterexampleDense_dense _ _ _ _ t.property

/-- TuringJump.Models.CodedCohen.Formula countability is supplied independently by a syntax coding. -/
theorem logicalRequirementSet_countable [Countable (CodedCondition P)] (M : ZFSet)
    (hM : {x : ZFSet | x ∈ M}.Countable) :
    (logicalRequirementSet (P := P) M).Countable := by
  let : Countable M := hM.to_subtype
  exact Set.countable_range _

end TuringJump.Models.SetForcing
