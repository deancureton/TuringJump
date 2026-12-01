module

public import TuringJump.Models.Moving.CollapseGroundTransport
public import TuringJump.Models.SetForcing.ZFCExtension

/-! Whole ordinary-generic ground diagrams along code-preserving order isomorphisms.
The inverse filter is constructed; all raw names and the evaluated extension stay identical. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
set_option backward.isDefEq.respectTransparency false
open FirstOrder
variable {P Q : ZFSet} [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

@[simp] theorem codePreservingFilter_inverse
    (e : CodedCondition P ≃o CodedCondition Q)
    (F : Order.PFilter (CodedCondition Q)) :
    codePreservingFilter e (codePreservingFilter e.symm F) = F := by
  ext q
  change q ∈ codePreservingFilter e (codePreservingFilter e.symm F) ↔ q ∈ F
  rw [mem_codePreservingFilter, mem_codePreservingFilter]
  change e (e.symm q) ∈ F ↔ q ∈ F
  rw [e.apply_symm_apply]

/-- Transport the actual pointwise truth and full-theory conclusion for every
ordinary model-generic filter, using its explicitly constructed inverse filter. -/
theorem genericGroundDiagram_codePreserving
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (M : ZFSet)
    (hDiagram : ∀ F : Order.PFilter (CodedCondition P),
      (∀ D ∈ M, CodedDense P D → ∃ p ∈ F, p.val ∈ D) →
      AtomicTruth M F ∧ LogicalTruth M F ∧
        (membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet P F}) ⊨
          membershipTheory)) :
    ∀ F : Order.PFilter (CodedCondition Q),
      (∀ D ∈ M, CodedDense Q D → ∃ q ∈ F, q.val ∈ D) →
      AtomicTruth M F ∧ LogicalTruth M F ∧
        (membershipSetStructure (codedExtension M {q | q ∈ genericFilterSet Q F}) ⊨
          membershipTheory) := by
  intro F hgeneric
  have hback (q : CodedCondition Q) : (e.symm q).val = q.val := by
    simpa only [e.apply_symm_apply] using (hval (e.symm q)).symm
  let F₀ := codePreservingFilter e.symm F
  have hg₀ : ∀ D ∈ M, CodedDense P D → ∃ p ∈ F₀, p.val ∈ D :=
    (modelGeneric_codePreserving e.symm hback F M).mpr hgeneric
  obtain ⟨ha, hl, ht⟩ := hDiagram F₀ hg₀
  have hround : codePreservingFilter e F₀ = F := codePreservingFilter_inverse e F
  refine ⟨?_, ?_, ?_⟩
  · rw [← hround]
    exact (atomicTruth_codePreserving e hval F₀ M).mpr ha
  · rw [← hround]
    exact (logicalTruth_codePreserving e hval F₀ M).mpr hl
  · rw [← hround, codedExtension_codePreserving e hval F₀ M]
    exact ht


end TuringJump.Models.SetForcing
