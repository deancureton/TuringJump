module

public import TuringJump.Models.SetForcing.LogicalGeneric

/-! Full finite-formula truth for every ordinary generic when actual native
dense-code membership has been realized in the same original ground model.
No existential ground construction or extension axiom is assumed or claimed. -/

@[expose] public section
namespace TuringJump.Models.SetForcing


variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem logical_truth_of_model_generic (M : ZFSet) (ht : M.IsTransitive)
    (hD : ∀ σ ∈ M, ∀ τ ∈ M, EqDecision (P := P) σ τ ∈ M)
    (hW : ∀ σ ∈ M, ∀ τ ∈ M, ∀ p : CodedCondition P,
      memWitnessDense p σ τ ∈ M)
    (hLD : ∀ {n} (φ : CodedCohen.Formula n) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      logicalDecision (P := P) {x | x ∈ M} φ v ∈ M)
    (hLW : ∀ {n} (φ : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet), (∀ i, v i ∈ M) →
      ∀ p : CodedCondition P, allCounterexampleDense {x | x ∈ M} φ v p ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hgeneric : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
    AtomicTruth M F ∧ LogicalTruth M F := by
  have hA : AtomicTruth M F := by
    apply atomic_truth_of_meets M ht F
    · intro sigma hsigma tau htau p hforce
      exact hgeneric _ (hW sigma hsigma tau htau p) (memWitnessDense_dense hforce)
    · intro sigma hsigma tau htau
      exact hgeneric _ (hD sigma hsigma tau htau) (EqDecision_dense sigma tau)
  refine ⟨hA,logical_truth_of_meets M F hA ?_ ?_⟩
  · intro n φ v hv
    exact hgeneric _ (hLD φ v hv) (logicalDecision_dense _ _ _)
  · intro n φ v hv p _ hp
    exact hgeneric _ (hLW φ v hv p) (allCounterexampleDense_dense _ _ _ _ hp)

end TuringJump.Models.SetForcing
