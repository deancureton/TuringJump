module

public import TuringJump.Models.SetForcing.PositiveRealNames

/-! Exact valuation of all-positive normalized names. Atomic truth is needed
only for the original name and checked numerals; the normalized name need not
belong to the ground model. Its value always removes non-natural junk. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- An arbitrary original raw name is normalized to exactly its natural-number
members, with no model-membership hypothesis for the normalized name. -/
theorem mem_codedNameEval_positiveRealName_iff
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (tau : ZFSet) (htau : tau ∈ M)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (x : ZFSet) :
    x ∈ codedNameEval {q | q ∈ genericFilterSet P F} (positiveRealName top tau) ↔
      ∃ n : ℕ, (finiteOrdinal n).value = x ∧
        (finiteOrdinal n).value ∈ codedNameEval {q | q ∈ genericFilterSet P F} tau := by
  let G : Set ZFSet := {q | q ∈ genericFilterSet P F}
  have hbit (n : ℕ) :
      (∃ q ∈ F, ForcesMem q (codedCheck top.val (finiteOrdinal n).value) tau) ↔
        (finiteOrdinal n).value ∈ codedNameEval G tau := by
    have h := (hTruth _ (hcheck n) tau htau).1
    rwa [codedNameEval_codedCheck G top.val htop] at h
  rw [mem_codedNameEval]
  constructor
  · rintro ⟨sigma,p,hp,hpG,heval⟩
    obtain ⟨n,q,he,hforce⟩ := (mem_positiveRealName top tau _).mp hp
    obtain ⟨hsigma,hpval⟩ := ZFSet.pair_inj.mp he
    have hqF : q ∈ F := (filterCode_mem_iff F q).mp (hpval ▸ hpG)
    refine ⟨n,?_,(hbit n).mp ⟨q,hqF,hforce⟩⟩
    rw [hsigma,codedNameEval_codedCheck G top.val htop] at heval
    exact heval
  · rintro ⟨n,hn,hmem⟩
    obtain ⟨q,hqF,hforce⟩ := (hbit n).mpr hmem
    refine ⟨codedCheck top.val (finiteOrdinal n).value,q.val,
      (pair_mem_positiveRealName top tau _ q).mpr ⟨n,rfl,hforce⟩,
      (filterCode_mem_iff F q).mpr hqF,?_⟩
    exact (codedNameEval_codedCheck G top.val htop _).trans hn

/-- The exact normalized value is the canonical real coding the trace of the
original value, even when the original raw value has non-natural members. -/
theorem codedNameEval_positiveRealName_eq_realSet_trace
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (tau : ZFSet) (htau : tau ∈ M)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M) :
    codedNameEval {q | q ∈ genericFilterSet P F} (positiveRealName top tau) =
      realSet (setTrace (codedNameEval {q | q ∈ genericFilterSet P F} tau)) := by
  apply ZFSet.ext
  intro x
  rw [mem_codedNameEval_positiveRealName_iff M F hTruth top htop tau htau hcheck,
    realSet,ZFSet.mem_sep]
  constructor
  · rintro ⟨n,rfl,hn⟩
    exact ⟨finiteOrdinal_mem_omega n,n,hn,rfl⟩
  · rintro ⟨_,n,hn,he⟩
    exact ⟨n,he,hn⟩

/-- Every normalized value is an actual real, without requiring the input
value itself to be a real. -/
theorem codedNameEval_positiveRealName_subset_omega
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (tau : ZFSet) (htau : tau ∈ M)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M) :
    codedNameEval {q | q ∈ genericFilterSet P F} (positiveRealName top tau) ⊆ omega.value := by
  rw [codedNameEval_positiveRealName_eq_realSet_trace M F hTruth top htop tau htau hcheck]
  exact realSet_subset_omega _

/-- Traces agree for arbitrary raw original names. -/
theorem setTrace_codedNameEval_positiveRealName
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (tau : ZFSet) (htau : tau ∈ M)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M) :
    setTrace (codedNameEval {q | q ∈ genericFilterSet P F} (positiveRealName top tau)) =
      setTrace (codedNameEval {q | q ∈ genericFilterSet P F} tau) := by
  rw [codedNameEval_positiveRealName_eq_realSet_trace M F hTruth top htop tau htau hcheck,
    setTrace_realSet]

/-- An original name whose actual value is a real is preserved exactly. -/
theorem codedNameEval_positiveRealName_eq_of_subset_omega
    (M : ZFSet) (F : Order.PFilter (CodedCondition P)) (hTruth : AtomicTruth M F)
    (top : CodedCondition P) (htop : top.val ∈ genericFilterSet P F)
    (tau : ZFSet) (htau : tau ∈ M)
    (hcheck : ∀ n : ℕ, codedCheck top.val (finiteOrdinal n).value ∈ M)
    (hreal : codedNameEval {q | q ∈ genericFilterSet P F} tau ⊆ omega.value) :
    codedNameEval {q | q ∈ genericFilterSet P F} (positiveRealName top tau) =
      codedNameEval {q | q ∈ genericFilterSet P F} tau := by
  rw [codedNameEval_positiveRealName_eq_realSet_trace M F hTruth top htop tau htau hcheck,
    realSet_setTrace _ hreal]

end TuringJump.Models.SetForcing
