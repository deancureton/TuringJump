module

public import TuringJump.Models.ZF.ArithmeticCohenDenseCodes

/-! Finite-word witnesses in the actual indexed column value. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Coding TuringJump.Forcing

/-- An actual condition in the column filter prescribing a whole initial word
makes that word a prefix of the actual evaluated column, including zero bits. -/
theorem column_meets_of_word {I : ZFSet} (j : ℕ ↪ I)
    (F : Order.PFilter (Condition I)) (Q : Set (List Bool))
    (h : ∃ q ∈ columnPFilter j F, ∃ w ∈ Q,
      ∀ i : Fin w.length, q.Mem i.val (w.get i)) :
    BinaryGeneric.Meets
      (setTrace (codedNameEval (code '' (F : Set (Condition I))) (columnName j))) Q := by
  classical
  obtain ⟨q,hq,w,hw,hbits⟩ := h
  obtain ⟨p,hp,hpq⟩ := (mem_columnPFilter_iff j F q).mp hq
  have hv (i : Fin w.length) :
      (i.val ∈ setTrace (codedNameEval (code '' (F : Set (Condition I)))
        (columnName j))) ↔ w.get i = true := by
    apply column_value_bit j F p hp i.val (w.get i)
    exact (mem_columnProjection j p i.val (w.get i)).mp (hpq ▸ hbits i)
  refine ⟨w.length,?_⟩
  have he : realPrefix
      (setReal (setTrace (codedNameEval (code '' (F : Set (Condition I)))
        (columnName j)))) w.length = w := by
    apply List.ext_getElem
    · simp [realPrefix]
    · intro i hi hj
      have hb := hv ⟨i,hj⟩
      simp only [List.get_eq_getElem] at hb
      simp only [realPrefix,List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      simpa [setReal] using hb
  exact he.symm ▸ hw

/-- The literal generic-filter labels equal the labels of the pulled-back
original filter. This connects both existing valuation interfaces. -/
theorem genericFilter_labels_eq {I : ZFSet}
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    {q | q ∈ genericFilterSet (conditionSet I) F} =
      code '' (originalConditionPFilter F : Set (Condition I)) := by
  ext z
  simp only [Set.mem_ofPred_eq,mem_genericFilterSet,Set.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(orderEquiv I).symm q,by simpa using hq,
      congrArg CodedCondition.val ((orderEquiv I).apply_symm_apply q)⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨orderEquiv I p,hp,rfl⟩

/-- The actual column evaluation is the real coding its own standard trace.
No genericity or total-column assumption is needed for this identity. -/
theorem eval_columnName_realSet_trace {I : ZFSet} (j : ℕ → I)
    (F : Order.PFilter (CodedCondition (conditionSet I))) :
    codedNameEval {q | q ∈ genericFilterSet (conditionSet I) F} (columnName j) =
      realSet (setTrace (codedNameEval
        {q | q ∈ genericFilterSet (conditionSet I) F} (columnName j))) := by
  rw [genericFilter_labels_eq,eval_columnName_pFilter,setTrace_realSet]

/-- Meeting the explicitly retained word code suffices for an actual model
column to meet that word requirement. Retention and density are deliberately
premises only of this intermediate lemma. -/
theorem column_meets_of_retained_word_code {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E)
    (Q : Set (List Bool))
    (hcode : columnDenseCode {q : Condition ℕ | ∃ w ∈ Q,
      ∀ i : Fin w.length, q.Mem i.val (w.get i)} ∈ M)
    (hdense : ∀ p : Condition ℕ, ∃ q,
      (∃ w ∈ Q, ∀ i : Fin w.length, q.Mem i.val (w.get i)) ∧ q ≤ p) :
    BinaryGeneric.Meets (setTrace (codedNameEval
      {q | q ∈ genericFilterSet (conditionSet I) F} (columnName j))) Q := by
  rw [genericFilter_labels_eq]
  apply column_meets_of_word j (originalConditionPFilter F) Q
  exact columnPFilter_meets_dense_of_model_generic hM hZF hw hI hP j hj F hg
    _ hcode hdense

/-- Every actual indexed column of the original model-generic filter is
arithmetic Cohen generic over the original retained base. All arithmetic dense
codes are derived inside the same ground model from its ZF axioms. -/
theorem column_arithmeticallyCohenGeneric {M I : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hw : omega.value ∈ M)
    (B : Set ℕ) (hB : realSet B ∈ M)
    (hI : I ∈ M) (hP : conditionSet I ∈ M) (j : ℕ ↪ I)
    (hj : columnIndexFunctionGraph j ∈ M)
    (F : Order.PFilter (CodedCondition (conditionSet I)))
    (hg : ∀ E ∈ M, CodedDense (conditionSet I) E → ∃ p ∈ F, p.val ∈ E) :
    ArithmeticallyCohenGeneric B (setTrace (codedNameEval
      {q | q ∈ genericFilterSet (conditionSet I) F} (columnName j))) := by
  intro n
  apply BinaryGeneric.cohenGeneric_of_meets
  intro e
  exact column_meets_of_retained_word_code hM hZF hw hI hP j hj F hg _
    (arithmetic_columnDenseCode_mem_zf hM hZF hw B hB n e)
    (cohenRequirementConditions_dense (jumpOracle n B) e)

end TuringJump.Models.IndexedCohen.Coding
