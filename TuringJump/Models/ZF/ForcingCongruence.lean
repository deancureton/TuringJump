module

public import TuringJump.Models.ZF.ForcingSemanticCompleteness

/-! Finite-name congruence in original-model forcing. Quantifiers continue to
range over the same original M; no ambient name-domain identification is used. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Actual parameter forcing equality preserves any finite formula in the
same original countable transitive ZF ground. -/
theorem forces_congr_iff_of_forcesEq_zf {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula n) (v w : Fin n → ZFSet)
    (hv : ∀ i, v i ∈ M) (hw : ∀ i, w i ∈ M) (p : CodedCondition P)
    (heq : ∀ i, ForcesEq p (v i) (w i)) :
    Forces {x | x ∈ M} phi v p ↔ Forces {x | x ∈ M} phi w p := by
  rw [forces_iff_all_model_generics_zf hMc hM hZF hω hP hO phi v hv,
    forces_iff_all_model_generics_zf hMc hM hZF hω hP hO phi w hw]
  have he (F : Order.PFilter (CodedCondition P)) (hp : p ∈ F)
      (hg : ∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) :
      (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (v i)) =
        (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (w i)) := by
    funext i
    exact (forcesEq_iff_all_model_generics_zf hMc hM hZF hω hP hO
      (v i) (w i) (hv i) (hw i) p).mp (heq i) F hp hg
  exact ⟨fun h F hp hg => he F hp hg ▸ h F hp hg,
    fun h F hp hg => (he F hp hg).symm ▸ h F hp hg⟩

end TuringJump.Models.SetForcing
