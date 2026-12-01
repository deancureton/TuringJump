module

public import TuringJump.OrderLanguage.AssignmentNativeData
public import TuringJump.OrderLanguage.AssignmentAlternationNormalization
public import TuringJump.Coding.Native.AssignmentPersistence

/-! Actual external persistence from the original finite range alternations. -/
@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Models Coding ClassicalDegree

/-- Two finite range tests turn any accepted assignment containing zero-prime in its range into an
actual persistent map of its original native ideal. -/
theorem NativeAssignmentData.persistent_of_twoRangeFormula
    {d : RelationCode 1} (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) {E : ℕ ≃ DecodedDomain d}
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    {b : AssignmentBundle → ClassicalDegree} (B : NativeAssignmentData d E b)
    (hzero : decodedUnary (assignmentUnary b 1) (jump (ofSet (∅ : Set ℕ))))
    (hTwo : (rangeExtensionFormula 2 d s a m z b).Realize id) :
    ∃ rho : B.native ≃o B.native,
      (∀ x : B.native, (rho x).val = (B.toRange x).val) ∧ Persistent rho := by
  have hzB : jump (ofSet (∅ : Set ℕ)) ∈ B.range := by
    change jump (ofSet (∅ : Set ℕ)) ∈ (B.range : Set ClassicalDegree)
    rw [B.range_coe]
    exact hzero
  apply exists_persistent_of_two_range_extensions B.native B.range B.toRange B.native_jump hzB
  intro y
  obtain ⟨c,hTyped,hExtension,hy,hNext⟩ :=
    (realize_rangeExtensionFormula_succ_normalized 1 d s a m z b id E hz hs ha hm).mp hTwo y
  obtain ⟨C⟩ := exists_nativeAssignmentData d s a m z E hz hs ha hm c hTyped
  obtain ⟨hBC,hagree⟩ := B.agreement_of_extension s a m z hz hs ha hm C hExtension
  refine ⟨C.native,C.range,hBC,C.toRange,C.native_countable,C.native_jump,?_,hagree,?_⟩
  · change y ∈ (C.range : Set ClassicalDegree)
    rw [C.range_coe]
    exact hy
  · intro t
    obtain ⟨q,hTypedQ,hExtensionQ,ht,_⟩ :=
      (realize_rangeExtensionFormula_succ_normalized 0 d s a m z c id E hz hs ha hm).mp hNext t
    obtain ⟨Q⟩ := exists_nativeAssignmentData d s a m z E hz hs ha hm q hTypedQ
    obtain ⟨hCQ,hagreeQ⟩ := C.agreement_of_extension s a m z hz hs ha hm Q hExtensionQ
    refine ⟨Q.native,Q.range,hCQ,Q.toRange,?_,hagreeQ⟩
    change t ∈ (Q.range : Set ClassicalDegree)
    rw [Q.range_coe]
    exact ht

/-- The actual three-stage pure-order test produces a persistent successor extending the entire
original native map. It does not invoke global extension. -/
theorem NativeAssignmentData.exists_persistent_of_threeRangeFormula
    {d : RelationCode 1} (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) {E : ℕ ≃ DecodedDomain d}
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    {b : AssignmentBundle → ClassicalDegree} (B : NativeAssignmentData d E b)
    (hThree : (threeRangeExtensionFormula d s a m z b).Realize id) :
    ∃ (c : AssignmentBundle → ClassicalDegree) (C : NativeAssignmentData d E c),
      ∃ hBC : (B.native : Set ClassicalDegree) ⊆ C.native,
      ∃ rho : C.native ≃o C.native, Persistent rho ∧
        (∀ x : C.native, (rho x).val = (C.toRange x).val) ∧
        ∀ x : B.native, (rho ⟨x.val,hBC x.property⟩).val = (B.toRange x).val := by
  obtain ⟨c,hTyped,hExtension,hzero,hTwo⟩ :=
    (realize_rangeExtensionFormula_succ_normalized 2 d s a m z b id E hz hs ha hm).mp hThree
      (jump (ofSet (∅ : Set ℕ)))
  obtain ⟨C⟩ := exists_nativeAssignmentData d s a m z E hz hs ha hm c hTyped
  obtain ⟨hBC,hagree⟩ := B.agreement_of_extension s a m z hz hs ha hm C hExtension
  obtain ⟨rho,hrho,hp⟩ := C.persistent_of_twoRangeFormula s a m z hz hs ha hm hzero hTwo
  exact ⟨c,C,hBC,rho,hp,hrho,fun x => (hrho _).trans (hagree x)⟩

/-- Every arbitrary accepted finite assignment passing the three-stage test
has an actual persistent extension; all native objects are constructed here. -/
theorem exists_persistent_nativeExtension_of_threeRangeFormula
    (d : RelationCode 1) (s : RelationCode 2) (a m : RelationCode 3)
    (z : ClassicalDegree) (E : ℕ ≃ DecodedDomain d)
    (hz : (E 0).val = z)
    (hs : ∀ i j, decodedBinary s (E i).val (E j).val ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary a (E i).val (E j).val (E k).val ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary m (E i).val (E j).val (E k).val ↔ k = i*j)
    (b : AssignmentBundle → ClassicalDegree)
    (hTyped : (bundledAssignmentFormula d s a m z b).Realize id)
    (hThree : (threeRangeExtensionFormula d s a m z b).Realize id) :
    ∃ (B : NativeAssignmentData d E b),
      ∃ (c : AssignmentBundle → ClassicalDegree) (C : NativeAssignmentData d E c),
      ∃ hBC : (B.native : Set ClassicalDegree) ⊆ C.native,
      ∃ rho : C.native ≃o C.native, Persistent rho ∧
        (∀ x : C.native, (rho x).val = (C.toRange x).val) ∧
        ∀ x : B.native, (rho ⟨x.val,hBC x.property⟩).val = (B.toRange x).val := by
  obtain ⟨B⟩ := exists_nativeAssignmentData d s a m z E hz hs ha hm b hTyped
  exact ⟨B,B.exists_persistent_of_threeRangeFormula s a m z hz hs ha hm hThree⟩

end TuringJump.OrderLanguage
