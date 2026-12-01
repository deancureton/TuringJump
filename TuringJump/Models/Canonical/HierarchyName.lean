module

public import TuringJump.Models.Definability.EquivariantName
public import TuringJump.Models.ForcingNames.Families

/-! Actual ordinal hierarchy names using the active-child Def constructor.
Structural covariance holds on the full original name universe. Evaluation
uses explicit retention of the earlier stages; its ground realization is a
separate construction, not an input hidden in the name definition. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName
open Order

variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- Actual transfinite recursion, with the original seed at zero, the actual
active-child Def name at successors, and actual indexed union names at limits. -/
noncomputable def canonicalHierarchyName (S : Set ZFSet) (top seed : ZFSet) (o : Ordinal) : ZFSet :=
  Ordinal.limitRecOn o seed (fun _ sigma => equivariantDefName (P := P) S sigma)
    (fun o _ f => SetForcing.codedIndexedUnionName (P := P) top
      (fun a : Set.Iio o => f a.val a.property))

@[simp] theorem canonicalHierarchyName_zero (S : Set ZFSet) (top seed : ZFSet) :
    canonicalHierarchyName (P := P) S top seed 0 = seed := by
  simp [canonicalHierarchyName]

@[simp] theorem canonicalHierarchyName_add_one (S : Set ZFSet) (top seed : ZFSet) (o : Ordinal) :
    canonicalHierarchyName (P := P) S top seed (o+1) =
      equivariantDefName (P := P) S (canonicalHierarchyName (P := P) S top seed o) := by
  simp [canonicalHierarchyName]

theorem canonicalHierarchyName_limit (S : Set ZFSet) (top seed : ZFSet)
    {o : Ordinal} (ho : IsSuccLimit o) :
    canonicalHierarchyName (P := P) S top seed o =
      SetForcing.codedIndexedUnionName (P := P) top
        (fun a : Set.Iio o => canonicalHierarchyName (P := P) S top seed a.val) :=
  Ordinal.limitRecOn_limit o _ _ _ ho


/-- Exact evaluation in the same native model is the original Def hierarchy,
including zero and the empty seed. All required prior-stage membership is
explicit here and still needs the separate actual ground construction. -/
theorem eval_canonicalHierarchyName_of_stages_mem
    {M : ZFSet} (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : SetForcing.LogicalTruth M F)
    (top : CodedCondition P) (htop : top ∈ F) (seed : ZFSet) (o : Ordinal)
    (hstage : ∀ a < o, canonicalHierarchyName (P := P) {x | x ∈ M} top.val seed a ∈ M) :
    codedNameEval {q | q ∈ genericFilterSet P F}
      (canonicalHierarchyName (P := P) {x | x ∈ M} top.val seed o) =
        DefinableSubsets.hierarchy (codedNameEval {q | q ∈ genericFilterSet P F} seed) o := by
  induction o using Ordinal.limitRecOn with
  | zero => simp only [canonicalHierarchyName_zero,DefinableSubsets.hierarchy_zero]
  | add_one o ih =>
    rw [canonicalHierarchyName_add_one,DefinableSubsets.hierarchy_add_one]
    rw [eval_equivariantDefName hM F hTruth (hstage o (lt_add_one o))]
    rw [ih (fun a ha => hstage a (ha.trans (lt_add_one o)))]
  | limit o ho ih =>
    rw [canonicalHierarchyName_limit _ _ _ ho,
      SetForcing.codedNameEval_codedIndexedUnionName F top htop,
      DefinableSubsets.hierarchy_limit _ ho]
    congr 1
    funext a
    exact ih a.val a.property (fun b hb => hstage b (hb.trans a.property))

end TuringJump.Models.DefinabilityName
