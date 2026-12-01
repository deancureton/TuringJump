module

public import TuringJump.OrderLanguage.AssignmentAlternationFormula

/-! Normalization of the actual finite range-extension syntax. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

private theorem assignmentFormula_normalize {α : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α)
    (I : RelationParams 1 → α) (G : RelationParams 2 → α)
    (w : α → ClassicalDegree) :
    (assignmentFormula d R I G).Realize w ↔
      (assignmentFormula (w ∘ d) (w ∘ R) (w ∘ I) (w ∘ G)).Realize id := by
  rw [assignmentFormula,realize_localAssignmentFormula,realize_assignmentFormula]
  have hreal (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())).Realize
        (Sum.elim w (fun _ : Unit => x)) ↔
      (interpretedRealFormula (w ∘ d) (w ∘ R) x).Realize id := by
    simpa only [Function.comp_def,Function.id_def,Sum.elim_inl,Sum.elim_inr] using
      interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())
        (Sum.elim w (fun _ : Unit => x)) id
  have hred (x y : ClassicalDegree) :
      (interpretedReductionFormula (Sum.inl ∘ d) (Sum.inl ∘ R)
        (Sum.inr (0 : Fin 2)) (Sum.inr 1)).Realize (Sum.elim w ![x,y]) ↔
      (interpretedReductionFormula (w ∘ d) (w ∘ R) x y).Realize id := by
    simpa only [Function.comp_def,Function.id_def,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one] using
      interpretedReductionFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R)
        (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.elim w ![x,y]) id
  simp only [AssignmentCondition,hreal,hred]

theorem bundledAssignmentFormula_context {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).val = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).val (E j).val (E k).val ↔ k = i*j) :
    (bundledAssignmentFormula d s a m z b).Realize w ↔
      (bundledAssignmentFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
        (w z) (w ∘ b)).Realize id := by
  unfold bundledAssignmentFormula typedAssignmentFormula
  simp only [Formula.realize_inf]
  apply and_congr
  · have hL := realize_arithmeticModelFormula d s a m z
      (assignmentBinary b 0) (assignmentBinary b 1) (assignmentBinary b 2)
      (assignmentUnary b 0) w E hz hs ha hm
    have hR := realize_arithmeticModelFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m) (w z)
      (assignmentBinary (w ∘ b) 0) (assignmentBinary (w ∘ b) 1)
      (assignmentBinary (w ∘ b) 2) (assignmentUnary (w ∘ b) 0) id E hz hs ha hm
    exact hL.trans hR.symm
  · apply and_congr
    · rw [realize_idealCodeFormula,realize_idealCodeFormula]
      rfl
    · exact assignmentFormula_normalize d (assignmentBinary b 0)
        (assignmentUnary b 1) (assignmentBinary b 3) w

private theorem modelTracePredicateFormula_normalize {α : Type}
    (d : RelationParams 1 → α) (R F : RelationParams 2 → α)
    (X : α) (P : RelationParams 1 → α) (w : α → ClassicalDegree) :
    (modelTracePredicateFormula d R F X P).Realize w ↔
      (modelTracePredicateFormula (w ∘ d) (w ∘ R) (w ∘ F) (w X) (w ∘ P)).Realize id := by
  simp only [modelTracePredicateFormula,Formula.realize_iAlls,Formula.realize_iExs,
    Formula.realize_imp,Formula.realize_iff,Formula.realize_inf,
    realize_unaryCodeFormula,realize_binaryCodeFormula]
  rfl

private theorem modelTraceEquivalentFormula_normalize {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R₀ F₀ : RelationParams 2 → α) (X₀ : α)
    (R₁ F₁ : RelationParams 2 → α) (X₁ : α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).val = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).val (E j).val (E k).val ↔ k = i*j) :
    (modelTraceEquivalentFormula d s a m z R₀ F₀ X₀ R₁ F₁ X₁).Realize w ↔
      (modelTraceEquivalentFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m) (w z)
        (w ∘ R₀) (w ∘ F₀) (w X₀) (w ∘ R₁) (w ∘ F₁) (w X₁)).Realize id := by
  simp only [modelTraceEquivalentFormula,Formula.realize_iExs,Formula.realize_inf]
  apply exists_congr
  intro q
  apply and_congr
  · apply and_congr
    · conv_lhs => rw [modelTracePredicateFormula_normalize]
      conv_rhs => rw [modelTracePredicateFormula_normalize]
      rfl
    · conv_lhs => rw [modelTracePredicateFormula_normalize]
      conv_rhs => rw [modelTracePredicateFormula_normalize]
      rfl
  · rw [realize_reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
        (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
        (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (Sum.elim w q) E hz hs ha hm,
      realize_reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
        (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
        (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) (Sum.elim w q) E hz hs ha hm,
      realize_reductionTraceFormula (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ s)
        (Sum.inl ∘ w ∘ a) (Sum.inl ∘ w ∘ m) (Sum.inl (w z))
        (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (Sum.elim id q) E hz hs ha hm,
      realize_reductionTraceFormula (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ s)
        (Sum.inl ∘ w ∘ a) (Sum.inl ∘ w ∘ m) (Sum.inl (w z))
        (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) (Sum.elim id q) E hz hs ha hm]
    rfl

theorem bundledAssignmentExtensionFormula_context {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b c : AssignmentBundle → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).val = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).val (E j).val (E k).val ↔ k = i*j) :
    (bundledAssignmentExtensionFormula d s a m z b c).Realize w ↔
      (bundledAssignmentExtensionFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
        (w z) (w ∘ b) (w ∘ c)).Realize id := by
  unfold bundledAssignmentExtensionFormula assignmentExtensionFormula
  rw [realize_localAssignmentExtensionFormula,realize_localAssignmentExtensionFormula]
  have hreal (R : RelationParams 2 → α) (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())).Realize
        (Sum.elim w (fun _ : Unit => x)) ↔
      (interpretedRealFormula (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ R) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) := by
    have hL := interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())
      (Sum.elim w (fun _ : Unit => x)) id
    have hR := interpretedRealFormula_context (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ R) (Sum.inr ())
      (Sum.elim id (fun _ : Unit => x)) id
    exact hL.trans hR.symm
  have heq (x y : ClassicalDegree) :
      (modelTraceEquivalentFormula (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a)
        (Sum.inl ∘ m) (Sum.inl z) (Sum.inl ∘ assignmentBinary b 0)
        (Sum.inl ∘ assignmentBinary b 2) (Sum.inr (0 : Fin 2))
        (Sum.inl ∘ assignmentBinary c 0) (Sum.inl ∘ assignmentBinary c 2)
        (Sum.inr 1)).Realize (Sum.elim w ![x,y]) ↔
      (modelTraceEquivalentFormula (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ s)
        (Sum.inl ∘ w ∘ a) (Sum.inl ∘ w ∘ m) (Sum.inl (w z))
        (Sum.inl ∘ assignmentBinary (w ∘ b) 0) (Sum.inl ∘ assignmentBinary (w ∘ b) 2)
        (Sum.inr (0 : Fin 2)) (Sum.inl ∘ assignmentBinary (w ∘ c) 0)
        (Sum.inl ∘ assignmentBinary (w ∘ c) 2) (Sum.inr 1)).Realize
        (Sum.elim id ![x,y]) := by
    conv_lhs => rw [modelTraceEquivalentFormula_normalize
      (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
      _ _ _ _ _ _ (Sum.elim w ![x,y]) E hz hs ha hm]
    conv_rhs => rw [modelTraceEquivalentFormula_normalize
      (Sum.inl ∘ w ∘ d) (Sum.inl ∘ w ∘ s) (Sum.inl ∘ w ∘ a)
      (Sum.inl ∘ w ∘ m) (Sum.inl (w z)) _ _ _ _ _ _
      (Sum.elim id ![x,y]) E hz hs ha hm]
    rfl
  simp only [AssignmentExtensionCondition,hreal,heq]
  rfl

theorem rangeExtensionFormula_context {α : Type}
    (k : ℕ) (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).val = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).val (E j).val (E k).val ↔ k = i*j) :
    (rangeExtensionFormula k d s a m z b).Realize w ↔
      (rangeExtensionFormula k (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
        (w z) (w ∘ b)).Realize id := by
  induction k generalizing α with
  | zero => simp [rangeExtensionFormula]
  | succ k ih =>
    rw [realize_rangeExtensionFormula_succ,realize_rangeExtensionFormula_succ]
    apply forall_congr'
    intro y
    apply exists_congr
    intro q
    dsimp only
    let l : α → (α ⊕ Unit) ⊕ AssignmentBundle := Sum.inl ∘ Sum.inl
    let l' : ClassicalDegree → (ClassicalDegree ⊕ Unit) ⊕ AssignmentBundle := Sum.inl ∘ Sum.inl
    let v := Sum.elim (Sum.elim w (fun _ : Unit => y)) q
    let v' := Sum.elim (Sum.elim id (fun _ : Unit => y)) q
    apply and_congr
    · have hL := bundledAssignmentFormula_context (l ∘ d) (l ∘ s) (l ∘ a) (l ∘ m)
        (l z) Sum.inr v E hz hs ha hm
      have hR := bundledAssignmentFormula_context (l' ∘ w ∘ d) (l' ∘ w ∘ s)
        (l' ∘ w ∘ a) (l' ∘ w ∘ m) (l' (w z)) Sum.inr v' E hz hs ha hm
      exact hL.trans hR.symm
    · apply and_congr
      · have hL := bundledAssignmentExtensionFormula_context (l ∘ d) (l ∘ s)
          (l ∘ a) (l ∘ m) (l z) (l ∘ b) Sum.inr v E hz hs ha hm
        have hR := bundledAssignmentExtensionFormula_context (l' ∘ w ∘ d) (l' ∘ w ∘ s)
          (l' ∘ w ∘ a) (l' ∘ w ∘ m) (l' (w z)) (l' ∘ w ∘ b) Sum.inr
          v' E hz hs ha hm
        exact hL.trans hR.symm
      · apply and_congr Iff.rfl
        have hL := ih (l ∘ d) (l ∘ s) (l ∘ a) (l ∘ m) (l z) Sum.inr v E hz hs ha hm
        have hR := ih (l' ∘ w ∘ d) (l' ∘ w ∘ s) (l' ∘ w ∘ a) (l' ∘ w ∘ m)
          (l' (w z)) Sum.inr v' E hz hs ha hm
        exact hL.trans hR.symm

/-- Exact next-stage semantics in original degree-valued parameters. All
normalization uses the shared actual standard arithmetic enumeration. -/
theorem realize_rangeExtensionFormula_succ_normalized {α : Type}
    (k : ℕ) (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (b : AssignmentBundle → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).val = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).val (E j).val (E k).val ↔ k = i*j) :
    (rangeExtensionFormula (k+1) d s a m z b).Realize w ↔
      ∀ y : ClassicalDegree, ∃ q : AssignmentBundle → ClassicalDegree,
        (bundledAssignmentFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
          (w z) q).Realize id ∧
        (bundledAssignmentExtensionFormula (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
          (w z) (w ∘ b) q).Realize id ∧
        decodedUnary (assignmentUnary q 1) y ∧
        (rangeExtensionFormula k (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m)
          (w z) q).Realize id := by
  rw [realize_rangeExtensionFormula_succ]
  apply forall_congr'
  intro y
  apply exists_congr
  intro q
  dsimp only
  let l : α → (α ⊕ Unit) ⊕ AssignmentBundle := Sum.inl ∘ Sum.inl
  let v := Sum.elim (Sum.elim w (fun _ : Unit => y)) q
  apply and_congr
  · exact bundledAssignmentFormula_context (l ∘ d) (l ∘ s) (l ∘ a) (l ∘ m)
      (l z) Sum.inr v E hz hs ha hm
  · apply and_congr
    · exact bundledAssignmentExtensionFormula_context (l ∘ d) (l ∘ s) (l ∘ a)
        (l ∘ m) (l z) (l ∘ b) Sum.inr v E hz hs ha hm
    · apply and_congr Iff.rfl
      exact rangeExtensionFormula_context k (l ∘ d) (l ∘ s) (l ∘ a) (l ∘ m)
        (l z) Sum.inr v E hz hs ha hm

end TuringJump.OrderLanguage
