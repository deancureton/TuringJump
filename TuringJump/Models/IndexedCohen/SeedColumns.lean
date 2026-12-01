module

public import TuringJump.Models.IndexedCohen.ArithmeticGeneric
public import TuringJump.Models.ZF.IndexedCohenHalfColumns
public import TuringJump.Models.IndexedCohen.AdaptiveReal

/-! One actual whole generic column is the initial variable-source triple.
The source is its even half; the companions are the halves of its odd half. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohenSeedColumns
open FirstOrder SetForcing IndexedCohen IndexedCohen.Coding
open IndexedCohenAdaptiveReal CohenInsertion Coding

def seedSourceReal {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Set ℕ :=
  indexedColumnReal (halfColumn j false) F

def seedLeftReal {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Set ℕ :=
  indexedColumnReal (halfColumn (halfColumn j true) false) F

def seedRightReal {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) : Set ℕ :=
  indexedColumnReal (halfColumn (halfColumn j true) true) F

@[simp] theorem indexedColumnReal_evenHalf {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    indexedColumnReal (halfColumn j false) F = evenPart (indexedColumnReal j F) := rfl

@[simp] theorem indexedColumnReal_oddHalf {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    indexedColumnReal (halfColumn j true) F = oddPart (indexedColumnReal j F) := rfl

/-- Exact decomposition of the same column, with no genericity hypothesis. -/
theorem indexedColumnReal_eq_seedTriple {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    indexedColumnReal j F = setJoin (seedSourceReal j F)
      (setJoin (seedLeftReal j F) (seedRightReal j F)) := by
  simp only [seedSourceReal,seedLeftReal,seedRightReal,indexedColumnReal_evenHalf,
    indexedColumnReal_oddHalf,setJoin_evenPart_oddPart]


/-- All three index graphs and actual names are retained in the same ground. -/
theorem seedColumn_data_mem_zf {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M) :
    (columnIndexFunctionGraph (halfColumn j false) ∈ M ∧
      columnName (halfColumn j false) ∈ M) ∧
    ∀ b : Bool, columnIndexFunctionGraph (halfColumn (halfColumn j true) b) ∈ M ∧
      columnName (halfColumn (halfColumn j true) b) ∈ M := by
  refine ⟨⟨halfColumn_indexGraph_mem_zf hM hZF hw hI j hj false,
    halfColumn_name_mem_zf hM hZF hw hI hP j hj false⟩,?_⟩
  intro b
  have hOdd := halfColumn_indexGraph_mem_zf hM hZF hw hI j hj true
  exact ⟨halfColumn_indexGraph_mem_zf hM hZF hw hI _ hOdd b,
    halfColumn_name_mem_zf hM hZF hw hI hP _ hOdd b⟩

/-- Original model genericity supplies arithmetic genericity of the whole
triple directly; no independent triple injection or preselected source occurs. -/
theorem seedTriple_arithmeticallyCohenGeneric {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (A : Set ℕ) (hA : realSet A ∈ M) (hI : I ∈ M) (hP : conditionSet I ∈ M)
    (j : ℕ ↪ I) (hj : columnIndexFunctionGraph j ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ArithmeticallyCohenGeneric A (setJoin (seedSourceReal j F)
      (setJoin (seedLeftReal j F) (seedRightReal j F))) := by
  have h := column_arithmeticallyCohenGeneric hM hZF hw A hA hI hP j hj F hg
  rw [← indexedColumnReal_eq_seedTriple]
  have he : setTrace (codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F}
      (columnName j)) = indexedColumnReal j F := by
    rw [genericFilter_labels_eq,eval_columnName_pFilter,setTrace_realSet]
    rfl
  rw [he] at h
  exact h

end TuringJump.Models.IndexedCohenSeedColumns
