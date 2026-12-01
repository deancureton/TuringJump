module

public import TuringJump.Models.ForcingNames.Families
public import TuringJump.Models.SetForcing.PositiveRealEvaluation
public import TuringJump.Models.SetForcing.RealNameCandidates

/-! A concrete name for the whole real collection of an actual evaluated
extension. Every candidate is normalized, so junk candidates add no nonreals.
The candidate set is an actual internal powerset, not an ambient powerset.
Membership of the family name itself in a ground model is a separate issue. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- All candidates are admitted at the same original label after actual
positive-bit normalization. No real-set value is supplied as a parameter. -/
noncomputable def realCollectionName (top : CodedCondition P) (K : ZFSet) : ZFSet :=
  codedFamilyName top.val (fun nu : K => positiveRealName top nu.val)

/-- The actual real collection, formed from the actual evaluated extension. -/
noncomputable def extensionRealObjects (M : ZFSet) (G : Set ZFSet) : ZFSet :=
  (codedExtension M G).sep (fun r => r ⊆ omega.value)

/-- Exact membership in the value of the whole-real collection name.
All candidates belong to the actual original ground; their values are
normalized again, which is harmless even for the candidate normalizing a real. -/
theorem mem_codedNameEval_realCollectionName_iff
    (M : ZFSet) (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (hPositive : ∀ tau ∈ M, positiveRealName top tau ∈ M)
    (K : ZFSet) (hKM : K ∈ M)
    (hCover : ∀ tau ∈ M, positiveRealName top tau ∈ K) (r : ZFSet) :
    r ∈ codedNameEval {q | q ∈ genericFilterSet P F} (realCollectionName top K) ↔
      r ∈ codedExtension M {q | q ∈ genericFilterSet P F} ∧ r ⊆ omega.value := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  rw [realCollectionName,codedNameEval_codedFamilyName G top.val htop,ZFSet.mem_range]
  constructor
  · rintro ⟨nu,hnu⟩
    have hnuM : nu.val ∈ M := hM K hKM nu.property
    have hnM : positiveRealName top nu.val ∈ M := hPositive nu.val hnuM
    have he : codedNameEval G (positiveRealName top nu.val) = r := hnu
    refine ⟨(mem_codedExtension M G r).mpr ⟨positiveRealName top nu.val,hnM,he⟩,?_⟩
    exact he ▸ codedNameEval_positiveRealName_subset_omega M F hTruth top htop nu.val hnuM hcheck
  · rintro ⟨hr,hreal⟩
    obtain ⟨tau,htau,heval⟩ := (mem_codedExtension M G r).mp hr
    have hrealTau : codedNameEval G tau ⊆ omega.value := heval.symm ▸ hreal
    have hn : codedNameEval G (positiveRealName top tau) = r :=
      (codedNameEval_positiveRealName_eq_of_subset_omega M F hTruth top htop tau htau hcheck hrealTau).trans heval
    let nu : K := ⟨positiveRealName top tau,hCover tau htau⟩
    refine ⟨nu,?_⟩
    have hnuM : nu.val ∈ M := hPositive tau htau
    have hnuReal : codedNameEval G nu.val ⊆ omega.value := hn.symm ▸ hreal
    exact (codedNameEval_positiveRealName_eq_of_subset_omega M F hTruth top htop
      nu.val hnuM hcheck hnuReal).trans hn

/-- The value is the actual whole real set of this same evaluated extension. -/
theorem codedNameEval_realCollectionName_eq
    (M : ZFSet) (hM : M.IsTransitive)
    (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (hPositive : ∀ tau ∈ M, positiveRealName top tau ∈ M)
    (K : ZFSet) (hKM : K ∈ M)
    (hCover : ∀ tau ∈ M, positiveRealName top tau ∈ K) :
    codedNameEval {q | q ∈ genericFilterSet P F} (realCollectionName top K) =
      extensionRealObjects M {q | q ∈ genericFilterSet P F} := by
  apply ZFSet.ext
  intro r
  rw [mem_codedNameEval_realCollectionName_iff M hM F hTruth top htop hcheck hPositive K hKM hCover,
    extensionRealObjects,ZFSet.mem_sep]


end TuringJump.Models.SetForcing
