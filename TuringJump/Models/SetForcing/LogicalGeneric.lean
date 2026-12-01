module

public import TuringJump.Models.SetForcing.LogicalTruth

/-! Actual generic filters satisfying the full finite-formula truth lemma.
All additional requirements are constructed and met. Their membership in an
arbitrary input model, and extension preservation of ZFC, are not asserted. -/

@[expose] public section
namespace TuringJump.Models.SetForcing

variable {P : ZFSet} [Preorder (CodedCondition P)]

def AtomicTruth (M : ZFSet) (F : Order.PFilter (CodedCondition P)) : Prop :=
  ∀ σ ∈ M, ∀ τ ∈ M,
    ((∃ p ∈ F, ForcesMem p σ τ) ↔
      codedNameEval {q | q ∈ genericFilterSet P F} σ ∈
        codedNameEval {q | q ∈ genericFilterSet P F} τ) ∧
    ((∃ p ∈ F, ForcesEq p σ τ) ↔
      codedNameEval {q | q ∈ genericFilterSet P F} σ =
        codedNameEval {q | q ∈ genericFilterSet P F} τ)

def LogicalTruth (M : ZFSet) (F : Order.PFilter (CodedCondition P)) : Prop :=
  ∀ {n} (φ : TuringJump.Models.CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
    ((∃ p ∈ F, Forces {x | x ∈ M} φ v p) ↔
      φ.Realize (codedExtension M {q | q ∈ genericFilterSet P F})
        (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (v i)))

theorem exists_logical_truth_filter [Countable (CodedCondition P)] (M : ZFSet)
    (hc : {x : ZFSet | x ∈ M}.Countable) (ht : M.IsTransitive)
    (p : CodedCondition P) :
    ∃ F : Order.PFilter (CodedCondition P), p ∈ F ∧
      (∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) ∧
      AtomicTruth M F ∧ LogicalTruth M F := by
  let C := atomicRequirementSet (P := P) M ∪ logicalRequirementSet (P := P) M
  have hC : C.Countable := (atomicRequirementSet_countable (P := P) M hc).union
    (logicalRequirementSet_countable (P := P) M hc)
  have hd : ∀ D ∈ C, CodedDense P D := by
    intro D hD
    rcases hD with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact atomicRequirement_dense M i
    · exact logicalRequirement_dense M i
  obtain ⟨F,hp,hgeneric,hmeet⟩ := exists_countable_model_generic_with_requirements
    M P hc C hC hd p
  have hA : AtomicTruth M F := by
    apply atomic_truth_of_meets M ht F
    · intro σ hσ τ hτ q hforce
      exact hmeet _ (Or.inl ⟨.inr ⟨((⟨σ,hσ⟩,⟨τ,hτ⟩),q),hforce⟩,rfl⟩)
    · intro σ hσ τ hτ
      exact hmeet _ (Or.inl ⟨.inl (⟨σ,hσ⟩,⟨τ,hτ⟩),rfl⟩)
  exact ⟨F,hp,hgeneric,hA,logical_truth_of_requirement_meets M F hA
    (fun D hD => hmeet D (Or.inr hD))⟩

end TuringJump.Models.SetForcing
