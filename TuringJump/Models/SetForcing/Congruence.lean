module

public import TuringJump.Models.SetForcing.Ground

/-! Actual ambient forcing respects forced coordinate equality. The proof
constructs a single expanded hull retaining all original name parameters,
transports forcing to its actual collapse, and uses ordinary-generic truth.
The original countable transitive poset container remains explicit. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open FirstOrder

variable {P : ZFSet.{0}} [Preorder (CodedCondition P)]

/-- Substitution for all original raw names, derived from actual collapse and
truth rather than assuming substitution for the recursive forcing relation. -/
theorem forces_congr_of_forcesEq
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : P ∈ A) (hOA : forcingOrderTable (P := P) ∈ A)
    (p : CodedCondition P) {n : ℕ} (phi : CodedCohen.Formula n)
    (v w : Fin n → ZFSet) (hEq : ∀ i, ForcesEq p (v i) (w i))
    (hphi : Forces Set.univ phi v p) : Forces Set.univ phi w p := by
  classical
  by_contra hnot
  obtain ⟨q,hqp,hneg⟩ := exists_forces_neg_of_not Set.univ phi w p hnot
  let extra : ℕ → ZFSet → ZFSet → ZFSet := fun k _ _ =>
    if hk : k < n then ZFSet.pair (v ⟨k,hk⟩) (w ⟨k,hk⟩) else ∅
  let f := operatorHullFunctions (P := P) extra
  let := membershipExpansionStructure (logicalClausePredicates (P := P)) f
  obtain ⟨T,e,hS,hn,_hBase,hExtra,hprops,htruth⟩ :=
    exists_fixed_operator_logical_ground extra A hAc hAt hPA hOA
  let S := expandedMembershipReduct T
  let M := transitiveModelSet e
  let d : S := ⟨finiteOrdinal 0,hn 0⟩
  have hpair (i : Fin n) : SetUniverse.mk (ZFSet.pair (v i) (w i)) ∈ S := by
    simpa only [extra,dite_eq_left i.isLt] using hExtra i.val d d
  let V : Fin n → S := fun i =>
    ⟨⟨v i⟩,(elementary_pair_components_mem S (v i) (w i) (hpair i)).1⟩
  let W : Fin n → S := fun i =>
    ⟨⟨w i⟩,(elementary_pair_components_mem S (v i) (w i) (hpair i)).2⟩
  have hO : SetUniverse.mk (forcingOrderTable (P := P)) ∈ S := hS _ hOA
  have himage (x : S) : collapseElement e x ∈ M :=
    (mem_collapseRange _ _).mpr ⟨e.symm x,rfl⟩
  have hV : ∀ i, collapseElement e (V i) ∈ M := fun i => himage (V i)
  have hW : ∀ i, collapseElement e (W i) ∈ M := fun i => himage (W i)
  have hposNative : Forces {x | x ∈ M} phi (fun i => collapseElement e (V i)) q :=
    (logicalForcing_expandedHull_collapse f (operatorHullFunctions_pair extra)
      T e hn A hAt hS hPA hO phi V q).mp (forces_mono Set.univ phi v hqp hphi)
  have hnegNative : Forces {x | x ∈ M} (.neg phi) (fun i => collapseElement e (W i)) q :=
    (logicalForcing_expandedHull_collapse f (operatorHullFunctions_pair extra)
      T e hn A hAt hS hPA hO (.neg phi) W q).mp hneg
  have hEqNative (i : Fin n) : ForcesEq q (collapseElement e (V i)) (collapseElement e (W i)) :=
    ((expansion_atomicForcing_collapse (logicalClausePredicates (P := P)) f
      logicalClausePredicates_zero logicalClausePredicates_one
      T e A hAt hS hPA hO (V i) (W i) q).2).mp (forcesEq_mono hqp (hEq i))
  have hc : {x : ZFSet | x ∈ M}.Countable := hprops.1
  obtain ⟨F,hq,hgeneric⟩ := exists_countable_model_generic M P hc q
  obtain ⟨hAtomic,hLogical⟩ := htruth F hgeneric
  let G : Set ZFSet := {r | r ∈ genericFilterSet P F}
  have heval : (fun i => codedNameEval G (collapseElement e (V i))) =
      (fun i => codedNameEval G (collapseElement e (W i))) := by
    funext i
    exact ((hAtomic _ (hV i) _ (hW i)).2).mp ⟨q,hq,hEqNative i⟩
  have hpos := (hLogical phi _ hV).mp ⟨q,hq,hposNative⟩
  have hneg' := (hLogical (.neg phi) _ hW).mp ⟨q,hq,hnegNative⟩
  change phi.Realize (codedExtension M G) (fun i => codedNameEval G (collapseElement e (V i))) at hpos
  change ¬ phi.Realize (codedExtension M G) (fun i => codedNameEval G (collapseElement e (W i))) at hneg'
  rw [heval] at hpos
  exact hneg' hpos

/-- Exact bidirectional substitution under actual coordinate forced equality. -/
theorem forces_congr_iff_of_forcesEq
    (A : ZFSet) (hAc : {x : ZFSet | x ∈ A}.Countable) (hAt : A.IsTransitive)
    (hPA : P ∈ A) (hOA : forcingOrderTable (P := P) ∈ A)
    (p : CodedCondition P) {n : ℕ} (phi : CodedCohen.Formula n)
    (v w : Fin n → ZFSet) (hEq : ∀ i, ForcesEq p (v i) (w i)) :
    Forces Set.univ phi v p ↔ Forces Set.univ phi w p :=
  ⟨forces_congr_of_forcesEq A hAc hAt hPA hOA p phi v w hEq,
    forces_congr_of_forcesEq A hAc hAt hPA hOA p phi w v
      (fun i => forcesEq_symm (hEq i))⟩

end TuringJump.Models.SetForcing
