module

public import TuringJump.Models.Collapse.OrderTable
public import TuringJump.Models.ZF.ForcingSeparationPowerset

/-! The original finite-word collapse forcing in arbitrary transitive ZF
models, including actual dense requirements and the same generic union graph. -/

@[expose] public section
namespace TuringJump.Models.CodedCollapse
open FirstOrder FirstOrder.Language


/-- The actual ambient set of all original finite-word conditions equals the
internal finite assignment collection constructed by ZF, including empty K. -/
theorem collapseConditionSet_mem_zf {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M) : collapseConditionSet K ∈ M := by
  obtain ⟨C,hCM,hC⟩ := SetSatisfaction.exists_exact_internal_assignment_collection_zf hM hZF hω hK
  have he : C = collapseConditionSet K := by
    ext f
    rw [hC,collapseConditionSet,ZFSet.mem_range]
    constructor
    · rintro ⟨n,v,rfl⟩
      exact ⟨List.ofFn v,rfl⟩
    · rintro ⟨w,rfl⟩
      refine ⟨w.length,(fun i => w[i]),?_⟩
      have hw : List.ofFn (fun i : Fin w.length => w[i]) = w := List.ofFn_get w
      simp only [SetSatisfaction.assignmentCode,hw]
  exact he ▸ hCM

/-- Actual forcing order table, using reverse graph inclusion on the same
finite sequence codes rather than arbitrary finite partial functions. -/
theorem forcingOrderTable_mem_zf {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M) :
    SetForcing.forcingOrderTable (P := collapseConditionSet K) ∈ M := by
  have hP := collapseConditionSet_mem_zf hM hZF hω hK
  have hPP := ZFSetClosure.prod_mem hM hZF hP hP
  let v : Fin 2 → membershipSetStructure M :=
    ![⟨⟨ZFSet.prod (collapseConditionSet K) (collapseConditionSet K)⟩,hPP⟩,
      ⟨⟨collapseConditionSet K⟩,hP⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF (DeltaZero.collapseOrderTest 1 2 : DeltaZero 3) v
  have he : ZFSet.sep (fun z => (DeltaZero.collapseOrderTest 1 2 : DeltaZero 3).Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value) (Fin.snoc (fun i => (v i).val) ⟨z⟩))
      (ZFSet.prod (collapseConditionSet K) (collapseConditionSet K)) =
      SetForcing.forcingOrderTable (P := collapseConditionSet K) := by
    ext z
    rw [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,DeltaZero.satisfies_collapseOrderTest]
    change (z ∈ ZFSet.prod (collapseConditionSet K) (collapseConditionSet K) ∧
      (∃ p ∈ collapseConditionSet K,∃ q ∈ collapseConditionSet K,z = ZFSet.pair p q ∧ q ⊆ p)) ↔ _
    have hh := collapseOrderTest_iff_mem K z
    rw [DeltaZero.satisfies_collapseOrderTest] at hh
    change (∃ p ∈ collapseConditionSet K,∃ q ∈ collapseConditionSet K,z = ZFSet.pair p q ∧ q ⊆ p) ↔ _ at hh
    rw [hh]
    exact and_iff_right_of_imp (fun hz => (ZFSet.mem_sep.mp hz).1)
  exact he ▸ hs

private theorem value_mem_of_pair {K f i y : ZFSet}
    (hf : f ∈ collapseConditionSet K) (hy : ZFSet.pair i y ∈ f) : y ∈ K := by
  obtain ⟨w,rfl⟩ := ZFSet.mem_range.mp hf
  obtain ⟨j,hj⟩ := (mem_sequenceCode K w _).mp hy
  exact (ZFSet.pair_inj.mp hj).2 ▸ (w[j]).property

/-- Every original value dense requirement is actually retained by ZF. -/
theorem valueRequirement_mem_zf {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M) (a : K) : valueRequirement K a ∈ M := by
  have hP := collapseConditionSet_mem_zf hM hZF hω hK
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨collapseConditionSet K⟩,hP⟩,⟨omega,hω⟩,⟨⟨a.val⟩,hM _ hK a.property⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF (DeltaZero.sequenceValueTest 1 2 3 : DeltaZero 4) v
  have he : ZFSet.sep (fun z => (DeltaZero.sequenceValueTest 1 2 3 : DeltaZero 4).Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value) (Fin.snoc (fun i => (v i).val) ⟨z⟩))
      (collapseConditionSet K) = valueRequirement K a := by
    ext f
    rw [valueRequirement,ZFSet.mem_sep,ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_sequenceValueTest]
    change (f ∈ collapseConditionSet K ∧ ∃ i ∈ omega.value,ZFSet.pair i a.val ∈ f) ↔ _
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨i,hi,hif⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff ⟨i⟩).mp hi
      exact ⟨n,congrArg SetUniverse.value hn ▸ hif⟩
    · rintro ⟨n,hn⟩
      exact ⟨_,finiteOrdinal_mem_omega n,hn⟩
  exact he ▸ hs

/-- Every original length dense requirement is actually retained by ZF. -/
theorem lengthRequirement_mem_zf {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M) (n : ℕ) : lengthRequirement K n ∈ M := by
  have hP := collapseConditionSet_mem_zf hM hZF hω hK
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨collapseConditionSet K⟩,hP⟩,⟨⟨K⟩,hK⟩,⟨finiteOrdinal n,hM _ hω (finiteOrdinal_mem_omega n)⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF (DeltaZero.sequenceLengthTest 1 2 3 : DeltaZero 4) v
  have he : ZFSet.sep (fun z => (DeltaZero.sequenceLengthTest 1 2 3 : DeltaZero 4).Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value) (Fin.snoc (fun i => (v i).val) ⟨z⟩))
      (collapseConditionSet K) = lengthRequirement K n := by
    ext f
    rw [lengthRequirement,ZFSet.mem_sep,ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_sequenceLengthTest]
    change (f ∈ collapseConditionSet K ∧ ∃ y ∈ K,ZFSet.pair (finiteOrdinal n).value y ∈ f) ↔ _
    apply and_congr_right
    intro hf
    exact ⟨fun ⟨y,_,hy⟩ => ⟨y,hy⟩,fun ⟨y,hy⟩ => ⟨y,value_mem_of_pair hf hy,hy⟩⟩
  exact he ▸ hs

/-- Ordinary M-genericity produces an actual omega-total surjection onto the
same old K. Nonemptiness is used only to make all length requirements dense. -/
theorem genericSequence_enumerates_of_model_generic {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M) (hne : K.Nonempty)
    (F : Order.PFilter (CodedCondition (collapseConditionSet K)))
    (hgeneric : ∀ D ∈ M,CodedDense (collapseConditionSet K) D → ∃ q ∈ F,q.val ∈ D) :
    (∀ x ∈ genericSequence K F,∃ k ∈ omega.value,∃ a ∈ K,x = ZFSet.pair k a) ∧
    (∀ k ∈ omega.value,∃! a : ZFSet,a ∈ K ∧ ZFSet.pair k a ∈ genericSequence K F) ∧
    (∀ a ∈ K,∃ k ∈ omega.value,ZFSet.pair k a ∈ genericSequence K F) :=
  genericSequence_enumerates K F
    (fun n => hgeneric _ (lengthRequirement_mem_zf hM hZF hω hK n) (lengthRequirement_dense K hne n))
    (fun a => hgeneric _ (valueRequirement_mem_zf hM hZF hω hK a) (valueRequirement_dense K a))

/-- The same union graph is actually in the same evaluated extension using
proved ZF generic-name retention and the actual union-name construction. -/
theorem genericSequence_mem_codedExtension_zf {M K : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hK : K ∈ M)
    (F : Order.PFilter (CodedCondition (collapseConditionSet K)))
    (top : CodedCondition (collapseConditionSet K)) (htop : top ∈ F) :
    genericSequence K F ∈ codedExtension M {q | q ∈ genericFilterSet (collapseConditionSet K) F} := by
  have hP := collapseConditionSet_mem_zf hM hZF hω hK
  have hOrder := forcingOrderTable_mem_zf hM hZF hω hK
  have hGN := generic_mem_codedExtension_zf hM hZF hω hP (hM _ hP top.mem)
    ((mem_genericFilterSet _ F top.val).mpr ⟨top,htop,rfl⟩) (genericFilterSet_subset _ F)
  exact SetForcing.codedExtension_sUnion_mem_zf F hM hZF hP hOrder hGN

end TuringJump.Models.CodedCollapse
