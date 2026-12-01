module

public import TuringJump.Models.IndexedCohen.ReservoirPrefixTransport

/-! Exact restriction equality carries every supported finite condition and
all smaller coordinate restrictions. This preserves the fixed program's
complement anchor during variable insertion and quarter reindexing. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open SetForcing

/-- Equality of the actual restricted filters preserves membership of every
condition supported there, including the selected complement anchor. -/
theorem mem_iff_of_restrictedPFilter_eq {I : ZFSet} (S : Set I)
    (F H : Order.PFilter (CodedCondition (conditionSet I)))
    (hRest : restrictedPFilter S F = restrictedPFilter S H)
    (p : CodedCondition (conditionSet I))
    (hp : (↑((orderEquiv I).symm p).support : Set I) ⊆ S) :
    p ∈ F ↔ p ∈ H := by
  have hle := IndexedCohenReservoirTransport.complement_anchor_le S p p le_rfl
    (fun i hi => hp hi)
  constructor
  · intro h
    have hS : projectCondition S p ∈ restrictedPFilter S F :=
      F.mem_of_le (includeRestricted_project_le S p) h
    rw [hRest] at hS
    exact H.mem_of_le hle hS
  · intro h
    have hS : projectCondition S p ∈ restrictedPFilter S H :=
      H.mem_of_le (includeRestricted_project_le S p) h
    rw [← hRest] at hS
    exact F.mem_of_le hle hS

/-- Unchanged coordinates on T include unchanged coordinates on every subset
S. No genericity, model or name-closure assumption enters this exact identity. -/
theorem restrictedPFilter_eq_of_subset {I : ZFSet} {S T : Set I} (hST : S ⊆ T)
    (F H : Order.PFilter (CodedCondition (conditionSet I)))
    (hRest : restrictedPFilter T F = restrictedPFilter T H) :
    restrictedPFilter S F = restrictedPFilter S H := by
  ext p
  change includeRestricted S p ∈ F ↔ includeRestricted S p ∈ H
  have hCode : code ((orderEquiv I).symm (includeRestricted S p)) ∈ restrictedConditionSet S := by
    have he := congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply (includeRestricted S p))
    change code ((orderEquiv I).symm (includeRestricted S p)) = p.val at he
    rw [he]
    exact p.mem
  exact mem_iff_of_restrictedPFilter_eq T F H hRest (includeRestricted S p)
    ((code_mem_restrictedConditionSet.mp hCode).trans hST)

end TuringJump.Models.IndexedCohen.Coding
