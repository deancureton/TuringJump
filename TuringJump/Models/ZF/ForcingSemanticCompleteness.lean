module

public import TuringJump.Models.ZF.ForcingTruth

/-! Semantic completeness over the same original countable transitive ZF
ground. The forcing name domain is M, never the ambient class of all names. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Original-model forcing is equivalent to truth in every ordinary generic
through the original condition. All needed generics and truth are constructed
from the original hypotheses; no countability of the whole forcing is assumed. -/
theorem forces_iff_all_model_generics_zf {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    {n : ℕ} (phi : CodedCohen.Formula n) (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ M)
    (p : CodedCondition P) :
    Forces {x | x ∈ M} phi v p ↔
      ∀ F : Order.PFilter (CodedCondition P), p ∈ F →
        (∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) →
        phi.Realize (codedExtension M {q | q ∈ genericFilterSet P F})
          (fun i => codedNameEval {q | q ∈ genericFilterSet P F} (v i)) := by
  constructor
  · intro h F hp hg
    exact ((forcing_truth_of_zf_model_generic hM hZF hω hP hO F hg).2 phi v hv).mp
      ⟨p,hp,h⟩
  · intro h
    by_contra hn
    obtain ⟨q,hqp,hneg⟩ := exists_forces_neg_of_not {x | x ∈ M} phi v p hn
    obtain ⟨F,hq,hg,_,hTruth⟩ := exists_countable_zf_truth_filter hM hZF hω hP hO hMc q
    have hfalse := (hTruth (.neg phi) v hv).mp ⟨q,hq,hneg⟩
    exact hfalse (h F (F.mem_of_le hqp hq) hg)

/-- Equality of full valuations in every ordinary generic is sufficient for
actual atomic forcing equality in the original preorder. -/
theorem forcesEq_iff_all_model_generics_zf {M : ZFSet}
    (hMc : {x : ZFSet | x ∈ M}.Countable) (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hω : omega.value ∈ M)
    (hP : P ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (sigma tau : ZFSet) (hs : sigma ∈ M) (ht : tau ∈ M) (p : CodedCondition P) :
    ForcesEq p sigma tau ↔
      ∀ F : Order.PFilter (CodedCondition P), p ∈ F →
        (∀ D ∈ M, CodedDense P D → ∃ q ∈ F, q.val ∈ D) →
        codedNameEval {q | q ∈ genericFilterSet P F} sigma =
          codedNameEval {q | q ∈ genericFilterSet P F} tau := by
  have hv (i : Fin 2) : (![sigma,tau] i) ∈ M := by
    fin_cases i <;> assumption
  simpa only [Forces,CodedCohen.Formula.Realize,Matrix.cons_val,Fin.reduceFinMk] using
    forces_iff_all_model_generics_zf hMc hM hZF hω hP hO
      (.eq (0 : Fin 2) 1) ![sigma,tau] hv p

end TuringJump.Models.SetForcing
