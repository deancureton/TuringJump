module

public import TuringJump.Models.SetForcing.RealCollectionCollapse
public import TuringJump.Models.Products.CandidateCountingGround
public import TuringJump.Models.SetForcing.Equivariance

/-! Collapse the checked-numeral names and their candidate powerset to the
native internal powerset. No ambient powerset of the collapsed model is
assumed to belong to that model. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.SetForcing
open FirstOrder FirstOrder.Language

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The entire original checked-numeral set moves to exactly the native
checked-numeral set. All standard numerals are retained; no arbitrary
original candidate or condition is assumed retained. -/
theorem collapseElement_checkedNumeralNames
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hPS : SetUniverse.mk P ∈ S)
    (top : HullCondition S P)
    (hcheck : ∀ a b : S, SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ S)
    (huncheck : ∀ a b : S, SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ S)
    (C : S) (hC : C.val.value = checkedNumeralNames top.val) :
    let Pc : S := ⟨⟨P⟩,hPS⟩
    letI := movingConditionPreorder e Pc
    collapseElement e C = checkedNumeralNames (movingConditionEquiv e Pc top) := by
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pc
  let topS := hullConditionElement top
  let CN (n : ℕ) : S :=
    ⟨⟨codedCheck top.val.val (finiteOrdinal n).value⟩,hcheck topS ⟨finiteOrdinal n,hn n⟩⟩
  have hc (n : ℕ) : collapseElement e (CN n) =
      codedCheck (movingConditionEquiv e Pc top).val (finiteOrdinal n).value := by
    have h := collapseElement_check e hcheck huncheck topS ⟨finiteOrdinal n,hn n⟩
    rw [collapseElement_numeral e hn n] at h
    exact h
  apply ZFSet.ext
  intro z
  rw [mem_collapseElement,checkedNumeralNames,ZFSet.mem_range]
  constructor
  · rintro ⟨Y,hY,hz⟩
    rw [hC] at hY
    obtain ⟨n,hn⟩ := ZFSet.mem_range.mp hY
    have hEq : Y = CN n := Subtype.ext (SetUniverse.ext hn.symm)
    exact ⟨n,(hc n).symm.trans (hEq ▸ hz)⟩
  · rintro ⟨n,hn⟩
    refine ⟨CN n,?_,(hc n).trans hn⟩
    rw [hC]
    exact ZFSet.mem_range_self n

/-- The original ambient strict powerset becomes the internal native strict
powerset, with the complete external membership criterion exposed. -/
theorem collapseElement_candidateRealNames_internal
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (hPS : SetUniverse.mk P ∈ S)
    (top : HullCondition S P)
    (hcheck : ∀ a b : S, SetUniverse.mk (codedCheck a.val.value b.val.value) ∈ S)
    (huncheck : ∀ a b : S, SetUniverse.mk (codedUncheck a.val.value b.val.value) ∈ S)
    (C B K : S)
    (hC : C.val.value = checkedNumeralNames top.val)
    (hB : B.val.value = ZFSet.prod (checkedNumeralNames top.val) P)
    (hK : K.val.value = candidateRealNames top.val) :
    let Pc : S := ⟨⟨P⟩,hPS⟩
    letI := movingConditionPreorder e Pc
    ∀ nu : ZFSet, nu ∈ collapseElement e K ↔ nu ∈ transitiveModelSet e ∧
      nu ⊆ ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc top)) (collapseElement e Pc) := by
  let Pc : S := ⟨⟨P⟩,hPS⟩
  let := movingConditionPreorder e Pc
  have hPow : K.val.value = ZFSet.powerset B.val.value := by
    rw [hK,hB]
    rfl
  have hBound : collapseElement e B =
      ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc top)) (collapseElement e Pc) := by
    rw [collapseElement_product e C Pc B (by rw [hC]; exact hB),
      collapseElement_checkedNumeralNames e hn hPS top hcheck huncheck C hC]
  change ∀ nu : ZFSet, nu ∈ collapseElement e K ↔ nu ∈ transitiveModelSet e ∧
    nu ⊆ ZFSet.prod (checkedNumeralNames (movingConditionEquiv e Pc top)) (collapseElement e Pc)
  intro nu
  rw [collapseElement_oldPowerset_internal e B K hPow,hBound]


end TuringJump.Models.SetForcing
