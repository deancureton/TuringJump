module

public import TuringJump.Models.Moving.CollapseForcing
public import TuringJump.Models.SetForcing.CodePreservingIso
public import TuringJump.Models.Products.ProductNameDecision

/-! Exact identification of a moved finite-word forcing with the canonical
native collapse forcing, including its actual ground hypotheses. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

namespace SetForcing

theorem fixedLogicalGroundProperties_of_eq {P Q : ZFSet}
    (p : Preorder (CodedCondition P)) (q : Preorder (CodedCondition Q))
    (h : P = Q) (ho : p = h.symm ▸ q) (M A : ZFSet) :
    @FixedLogicalGroundProperties P p M A ↔ @FixedLogicalGroundProperties Q q M A := by
  subst Q
  cases ho
  rfl

/-- The actual bounded separation code is invariant under a code-preserving
change of the forcing order presentation. -/
theorem forcedNamePart_codePreserving {P Q : ZFSet}
    [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]
    (e : CodedCondition P ≃o CodedCondition Q)
    (hval : ∀ p, (e p).val = p.val) (top p : CodedCondition P) (σ D : ZFSet) :
    forcedNamePart (e top) (e p) σ D = forcedNamePart top p σ D := by
  apply ZFSet.ext
  intro x
  simp only [forcedNamePart,ZFSet.mem_sep,hval]
  exact and_congr_right (fun _ =>
    (atomicForcing_codePreserving e hval (codedCheck top.val x) σ).1 p)

end SetForcing

/-- This order isomorphism fixes every raw condition code. Unlike the
hull-to-native map, neither side has original off-hull conditions. -/
noncomputable def movingCollapseNativeOrderIso
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e P
    CodedCondition (collapseElement e P) ≃o
      CodedCondition (CodedCollapse.collapseConditionSet (collapseElement e D)) := by
  letI := collapsePreorderOfEq D.val.value P.val.value hP
  letI := movingConditionPreorder e P
  exact (movingConditionOrderIso e P).symm.trans
    (movingCollapseConditionOrderIso e hn hw D P hP)

@[simp] theorem movingCollapseNativeOrderIso_val
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e P
    ∀ p, (movingCollapseNativeOrderIso e hn hw D P hP p).val = p.val := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  intro p
  exact movingConditionEquiv_symm_val e P p

/-- Actual native ground properties transfer to the independently defined
canonical reverse-prefix forcing, using the proved preorder equality. -/
theorem movingCollapse_fixedLogicalGroundProperties
    {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (e : ℕ ≃ S) (hn : ∀ n, finiteOrdinal n ∈ S) (hw : omega ∈ S) (D P : S)
    (hP : P.val.value = CodedCollapse.collapseConditionSet D.val.value) (M A : ZFSet) :
    letI := collapsePreorderOfEq D.val.value P.val.value hP
    letI := movingConditionPreorder e P
    SetForcing.FixedLogicalGroundProperties (P := collapseElement e P) M A ↔
      SetForcing.FixedLogicalGroundProperties
        (P := CodedCollapse.collapseConditionSet (collapseElement e D)) M A := by
  let := collapsePreorderOfEq D.val.value P.val.value hP
  exact SetForcing.fixedLogicalGroundProperties_of_eq _ _
    (collapseElement_collapseConditionSet e hn hw D P hP)
    (movingCollapseConditionPreorder_eq e hn hw D P hP) M A

end TuringJump.Models
