module

public import TuringJump.Models.Collapse.MovingConditions
public import TuringJump.Models.Collapse.Formula
public import TuringJump.Models.Collapse.ModelGeneric

/-! The actual finite-sequence collapse poset commutes with collapse of an
arbitrary elementary hull. No retention of all original conditions is needed. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- Bounded formulas move along the actual collapse, and are then absolute
for its transitive range. -/
theorem collapseElement_deltaZero {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) {n : ℕ} (p : DeltaZero n) (v : Fin n → S) :
    p.Satisfies (· ∈ ·) (fun i => (v i).val.value) ↔
      p.Satisfies (· ∈ ·) (fun i => collapseElement e (v i)) := by
  have h := collapseElement_map_formula e p.compile.toFormula
    (Sum.elim Empty.elim v)
  simp only [BoundedFormula.realize_toFormula] at h
  rw [show ((fun i => (Sum.elim Empty.elim v i).val) ∘ Sum.inl) = Empty.elim
    from funext (fun i => i.elim),
    show ((fun i => collapseElementEquiv e (Sum.elim Empty.elim v i)) ∘ Sum.inl) =
      Empty.elim from funext (fun i => i.elim)] at h
  simp only [Function.comp_def, Sum.elim_inr] at h
  rw [DeltaZero.realize_compile_absolute (transitiveModelSet_transitive e)] at h
  simpa only [DeltaZero.realize_compile, DeltaZero.satisfies_setUniverse,
    collapseElementEquiv_value] using h

/-- Omega is unchanged when all original finite ordinals are retained. -/
theorem collapseElement_omega {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) :
    collapseElement e ⟨omega,hw⟩ = omega.value :=
  modelCollapse_omegaIndex e hn hw

/-- Exact finite-word membership transport for arbitrary original parameters. -/
theorem collapseElement_finiteSequence_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D f : S) :
    f.val.value ∈ CodedCollapse.collapseConditionSet D.val.value ↔
      collapseElement e f ∈ CodedCollapse.collapseConditionSet (collapseElement e D) := by
  have h := collapseElement_deltaZero e
    (DeltaZero.finiteSequenceTest 0 1 2 : DeltaZero 3) ![⟨omega,hw⟩,D,f]
  have ha : (fun i => ((![⟨omega,hw⟩,D,f] : Fin 3 → S) i).val.value) =
      ![omega.value,D.val.value,f.val.value] := by funext i; fin_cases i <;> rfl
  have hb : (fun i => collapseElement e ((![⟨omega,hw⟩,D,f] : Fin 3 → S) i)) =
      ![omega.value,collapseElement e D,collapseElement e f] := by
    funext i; fin_cases i <;> simp [collapseElement_omega e hn hw]
  rw [ha,hb,CodedCollapse.finiteSequenceTest_iff_mem,
    CodedCollapse.finiteSequenceTest_iff_mem] at h
  exact h

/-- The collapsed original condition object is all actual native finite words,
including native words whose original preimages were not prescribed in advance. -/
theorem collapseElement_collapseConditionSet
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    collapseElement e P = CodedCollapse.collapseConditionSet (collapseElement e D) := by
  apply ZFSet.ext
  intro f
  rw [mem_collapseElement]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (collapseElement_finiteSequence_iff e hn hw D x).mp (hP ▸ hx)
  · intro hf
    have hwM : omega.value ∈ transitiveModelSet e := by
      rw [← collapseElement_omega e hn hw]
      exact (collapseElementEquiv e ⟨omega,hw⟩).property
    have hfM : f ∈ transitiveModelSet e :=
      transitiveModel_finiteSequence_mem (transitiveModelSet_transitive e)
        (transitiveModelStructure_model e) hwM (collapseElementEquiv e D).property
        ((CodedCollapse.finiteSequenceTest_iff_mem _ _).mpr hf)
    obtain ⟨i,hi⟩ := (mem_collapseRange _ _).mp hfM
    have he : collapseElement e (e i) = f := by
      simpa only [collapseElement,e.symm_apply_apply,modelCollapse] using hi
    refine ⟨e i,?_,he⟩
    rw [hP]
    exact (collapseElement_finiteSequence_iff e hn hw D (e i)).mpr (he ▸ hf)

/-- Literal subset reflection, without retaining every ambient member. -/
theorem collapseElement_subset_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (x y : S) :
    collapseElement e x ⊆ collapseElement e y ↔ x.val.value ⊆ y.val.value := by
  have h := collapseElement_deltaZero e
    (DeltaZero.allMem 0 (.mem (Fin.last 2) (1 : Fin 2).castSucc)) ![x,y]
  simpa only [DeltaZero.Satisfies, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, ZFSet.subset_def] using h.symm

/-- The canonical original reverse-prefix preorder, with its condition object
written as an arbitrary equal original set P. -/
@[instance_reducible] noncomputable def collapsePreorderOfEq (D P : ZFSet)
    (hP : P = CodedCollapse.collapseConditionSet D) : Preorder (CodedCondition P) :=
  hP.symm ▸ CodedCollapse.forcingPreorder D

theorem collapsePreorderOfEq_le_iff (D P : ZFSet)
    (hP : P = CodedCollapse.collapseConditionSet D) (p q : CodedCondition P) :
    letI := collapsePreorderOfEq D P hP
    p ≤ q ↔ q.val ⊆ p.val := by
  subst P
  exact CodedCollapse.le_iff_subset D p q

/-- Equality of set objects induces the literal identity on condition codes. -/
def conditionEquivOfEq {P Q : ZFSet} (h : P = Q) : CodedCondition P ≃ CodedCondition Q where
  toFun p := ⟨p.val,h ▸ p.mem⟩
  invFun p := ⟨p.val,h.symm ▸ p.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All restricted original conditions correspond to all canonical native
finite-sequence conditions; the code is the actual Mostowski image. -/
noncomputable def movingCollapseConditionEquiv
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    HullCondition S P.val.value ≃
      CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e D)) :=
  (movingConditionEquiv e P).trans
    (conditionEquivOfEq (collapseElement_collapseConditionSet e hn hw D P hP))

@[simp] theorem movingCollapseConditionEquiv_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value)
    (p : HullCondition S P.val.value) :
    (movingCollapseConditionEquiv e hn hw D P hP p).val =
      collapseElement e (hullConditionElement p) := rfl

/-- Actual order isomorphism to the independently defined canonical native
finite-word reverse-prefix order. No order-identification premise is supplied. -/
noncomputable def movingCollapseConditionOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    HullCondition S P.val.value ≃o
      CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e D)) := by
  letI := collapsePreorderOfEq D.val.value P.val.value hP
  exact { movingCollapseConditionEquiv e hn hw D P hP with
    map_rel_iff' := by
      intro p q
      rw [CodedCollapse.le_iff_subset, movingCollapseConditionEquiv_val,
        movingCollapseConditionEquiv_val, collapseElement_subset_iff]
      exact (collapsePreorderOfEq_le_iff D.val.value P.val.value hP p.val q.val).symm }

/-- The moved preorder itself is the canonical native collapse preorder,
transported only across the proved equality of condition objects. -/
theorem movingCollapseConditionPreorder_eq
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    movingConditionPreorder e P = collapsePreorderOfEq (collapseElement e D)
      (collapseElement e P) (collapseElement_collapseConditionSet e hn hw D P hP) := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  apply Preorder.ext
  intro p q
  change ((movingConditionEquiv e P).symm p).val ≤
    ((movingConditionEquiv e P).symm q).val ↔ _
  rw [collapsePreorderOfEq_le_iff, collapsePreorderOfEq_le_iff]
  have h := collapseElement_subset_iff e
    (hullConditionElement ((movingConditionEquiv e P).symm q))
    (hullConditionElement ((movingConditionEquiv e P).symm p))
  simpa only [movingConditionEquiv_symm_val, hullConditionElement_value] using h.symm

@[simp] theorem collapseSequenceCode_nil (D : ZFSet) :
    CodedCollapse.sequenceCode D [] = ∅ := by
  ext z
  simp [CodedCollapse.sequenceCode, ZFSet.mem_range]

/-- The original empty word is retained by every hull containing the finite
ordinals. It is the greatest condition for the canonical collapse order. -/
noncomputable def hullCollapseEmptyCondition
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (hn : ∀ n, finiteOrdinal n ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    HullCondition S P.val.value :=
  ⟨⟨∅,by
      rw [hP, CodedCollapse.collapseConditionSet, ZFSet.mem_range]
      exact ⟨[],collapseSequenceCode_nil _⟩⟩,by
    have h : SetUniverse.mk (∅ : ZFSet) = finiteOrdinal 0 :=
      SetUniverse.ext finiteOrdinal_zero_value.symm
    rw [h]
    exact hn 0⟩

/-- The actual original empty top maps to the actual native empty top. -/
@[simp] theorem movingCollapseConditionEquiv_empty
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    movingCollapseConditionEquiv e hn hw D P hP (hullCollapseEmptyCondition hn D P hP) =
      CodedCollapse.wordEquiv (collapseElement e D) [] := by
  apply CodedCondition.ext
  rw [movingCollapseConditionEquiv_val, CodedCollapse.val_wordEquiv, collapseSequenceCode_nil]
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement]
  simp only [hullConditionElement_value, hullCollapseEmptyCondition, ZFSet.notMem_empty,
    false_and, exists_false]


end TuringJump.Models
