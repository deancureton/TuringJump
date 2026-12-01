module

public import TuringJump.Coding.ArithmeticCohen.FiberDecision
public import TuringJump.Coding.Binary.ComputableDense
public import TuringJump.Coding.Binary.PrefixDegree

/-! Actual arithmetic genericity is preserved by every original finite prefix. -/

@[expose] public section
namespace TuringJump.Coding
open BinaryGeneric Forcing

/-- The same base A and every actual finite jump are preserved. The pullback membership algorithm
is constructed from the original arithmetic requirements. -/
theorem ArithmeticallyCohenGeneric.prependSet {A G : Set ℕ}
    (hG : ArithmeticallyCohenGeneric A G) (p : List Bool) :
    ArithmeticallyCohenGeneric A (BinaryGeneric.prependSet p G) := by
  classical
  apply BinaryGeneric.arithmeticGeneric_of_meets
  intro n
  obtain ⟨d,hd,ht⟩ := exists_arithmeticRequirement_decider A n
  have hAppend : Primrec (fun w : List Bool => p ++ w) :=
    Primrec.list_append.comp (.const p) .id
  have hc := computableIn_comp_general hd hAppend.computableIn
  have hDec : ComputableIn {oracle (jumpOracle (n.unpair.1+2) A)}
      (fun w : List Bool => decide (w ∈ prefixPullback p (arithmeticRequirement A n))) := by
    apply hc.of_eq
    intro w
    apply congrArg Part.some
    exact Bool.eq_iff_iff.mpr ((ht (p ++ w)).trans
      ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩)
  exact meets_prependSet p G
    (BinaryGeneric.CohenGeneric.meets_computable_dense (hG (n.unpair.1+2))
      (prefixPullback p (arithmeticRequirement A n))
      (prefixPullback_dense p (wordDecision_dense _)) hDec)

end TuringJump.Coding
