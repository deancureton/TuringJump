module

public import TuringJump.Models.Collapse.ForcingSyntax
public import TuringJump.Models.Collapse.GenericSequence

/-! Actual ground-model realization of finite-sequence collapse forcing. -/

@[expose] public section
namespace TuringJump.Models.CodedCollapse
open FirstOrder FirstOrder.Language

theorem finiteSequenceTest_iff_mem (A f : ZFSet) :
    (DeltaZero.finiteSequenceTest 0 1 2 : DeltaZero 3).Satisfies (· ∈ ·)
      ![omega.value, A, f] ↔ f ∈ collapseConditionSet A := by
  rw [finiteSequenceTest_iff, collapseConditionSet, ZFSet.mem_range]
  constructor
  · rintro ⟨n,g,hg,rfl⟩
    let w : List A := List.ofFn (fun i => (⟨g i, hg i⟩ : A))
    refine ⟨w, ?_⟩
    apply ZFSet.ext
    intro z
    simp only [sequenceCode, ZFSet.mem_range]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, by simpa [w] using i.isLt⟩, ?_⟩
      simpa [w] using hi
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, by simp [w]⟩, ?_⟩
      simpa [w] using hi
  · rintro ⟨w,rfl⟩
    exact ⟨w.length, fun i => (w[i]).val, fun i => (w[i]).property, rfl⟩

theorem transitiveModel_sequenceCode_mem {M A : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hw : omega.value ∈ M) (hA : A ∈ M) (w : List A) : sequenceCode A w ∈ M := by
  exact transitiveModel_finiteSequence_mem hM ht hw hA
    ((finiteSequenceTest_iff_mem A _).mpr (ZFSet.mem_range.mpr ⟨w,rfl⟩))

/-- The entire actual collapse poset belongs to M, using its internal powerset. -/
theorem transitiveModel_collapseConditionSet_mem {M A : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hw : omega.value ∈ M) (hA : A ∈ M) : collapseConditionSet A ∈ M := by
  have hp := transitiveModel_prod_mem hM ht hw hA
  obtain ⟨U,hUM,hU⟩ := transitiveModel_internalPowerset hM ht hp
  let v : Fin 3 → membershipSetStructure M := ![⟨⟨omega.value⟩,hw⟩,⟨⟨A⟩,hA⟩,⟨⟨U⟩,hUM⟩]
  have hs := transitiveModel_deltaZero_sep_mem hM ht
    (DeltaZero.finiteSequenceTest 0 1 3 : DeltaZero 4) v 2
  have he : ZFSet.sep (fun z =>
      (DeltaZero.finiteSequenceTest 0 1 3 : DeltaZero 4).Satisfies
        (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) U = collapseConditionSet A := by
    ext f
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_finiteSequenceTest]
    change (f ∈ U ∧ (∃ d ∈ omega.value, f ⊆ ZFSet.prod d A ∧ _)) ↔ _
    have hf : (∃ d ∈ omega.value, f ⊆ ZFSet.prod d A ∧
      (∀ i ∈ d, ∃ y ∈ A, ZFSet.pair i y ∈ f) ∧
      (∀ i ∈ d, ∀ y ∈ A, ∀ z ∈ A,
        ZFSet.pair i y ∈ f → ZFSet.pair i z ∈ f → y = z)) ↔
        f ∈ collapseConditionSet A := by
      exact (DeltaZero.satisfies_finiteSequenceTest 0 1 2
        ![omega.value,A,f]).symm.trans (finiteSequenceTest_iff_mem A f)
    change (f ∈ U ∧ (∃ d ∈ omega.value, f ⊆ ZFSet.prod d A ∧
      (∀ i ∈ d, ∃ y ∈ A, ZFSet.pair i y ∈ f) ∧
      (∀ i ∈ d, ∀ y ∈ A, ∀ z ∈ A,
        ZFSet.pair i y ∈ f → ZFSet.pair i z ∈ f → y = z))) ↔ _
    rw [hf]
    refine ⟨And.right, fun hf => ⟨?_,hf⟩⟩
    obtain ⟨w,rfl⟩ := ZFSet.mem_range.mp hf
    apply (hU _ (transitiveModel_sequenceCode_mem hM ht hw hA w)).mpr
    intro z hz
    obtain ⟨i,rfl⟩ := (mem_sequenceCode A w z).mp hz
    exact ZFSet.mem_prod.mpr ⟨_,finiteOrdinal_mem_omega _,_,(w[i]).property,rfl⟩
  exact he ▸ hs

private theorem value_mem_of_pair_mem {A f i y : ZFSet}
    (hf : f ∈ collapseConditionSet A) (hy : ZFSet.pair i y ∈ f) : y ∈ A := by
  obtain ⟨w,rfl⟩ := ZFSet.mem_range.mp hf
  obtain ⟨j,hj⟩ := (mem_sequenceCode A w _).mp hy
  exact (ZFSet.pair_inj.mp hj).2 ▸ (w[j]).property

theorem transitiveModel_valueRequirement_mem {M A : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hw : omega.value ∈ M) (hA : A ∈ M) (a : A) : valueRequirement A a ∈ M := by
  have hP := transitiveModel_collapseConditionSet_mem hM ht hw hA
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨omega.value⟩,hw⟩,⟨⟨a.val⟩,hM _ hA a.property⟩,⟨⟨collapseConditionSet A⟩,hP⟩]
  have hs := transitiveModel_deltaZero_sep_mem hM ht
    (DeltaZero.sequenceValueTest 0 1 3 : DeltaZero 4) v 2
  have he : ZFSet.sep (fun z =>
      (DeltaZero.sequenceValueTest 0 1 3 : DeltaZero 4).Satisfies
        (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (collapseConditionSet A) = valueRequirement A a := by
    ext f
    rw [valueRequirement, ZFSet.mem_sep, ZFSet.mem_sep,
      DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_sequenceValueTest]
    change (f ∈ collapseConditionSet A ∧ ∃ i ∈ omega.value, ZFSet.pair i a.val ∈ f) ↔ _
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨i,hi,hif⟩
      obtain ⟨n,hn⟩ := (mem_omega_iff ⟨i⟩).mp hi
      exact ⟨n,congrArg SetUniverse.value hn ▸ hif⟩
    · rintro ⟨n,hn⟩
      exact ⟨_,finiteOrdinal_mem_omega n,hn⟩
  exact he ▸ hs

theorem transitiveModel_lengthRequirement_mem {M A : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hw : omega.value ∈ M) (hA : A ∈ M) (n : ℕ) : lengthRequirement A n ∈ M := by
  have hP := transitiveModel_collapseConditionSet_mem hM ht hw hA
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨A⟩,hA⟩,⟨finiteOrdinal n,hM _ hw (finiteOrdinal_mem_omega n)⟩,
      ⟨⟨collapseConditionSet A⟩,hP⟩]
  have hs := transitiveModel_deltaZero_sep_mem hM ht
    (DeltaZero.sequenceLengthTest 0 1 3 : DeltaZero 4) v 2
  have he : ZFSet.sep (fun z =>
      (DeltaZero.sequenceLengthTest 0 1 3 : DeltaZero 4).Satisfies
        (fun x y : SetUniverse => x.value ∈ y.value)
        (Fin.snoc (fun i => (v i).val) ⟨z⟩)) (collapseConditionSet A) = lengthRequirement A n := by
    ext f
    rw [lengthRequirement, ZFSet.mem_sep, ZFSet.mem_sep,
      DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_sequenceLengthTest]
    change (f ∈ collapseConditionSet A ∧ ∃ y ∈ A, ZFSet.pair (finiteOrdinal n).value y ∈ f) ↔ _
    apply and_congr_right
    intro hf
    exact ⟨fun ⟨y,_,hy⟩ => ⟨y,hy⟩, fun ⟨y,hy⟩ => ⟨y,value_mem_of_pair_mem hf hy,hy⟩⟩
  exact he ▸ hs


end TuringJump.Models.CodedCollapse
