module

public import TuringJump.Models.Canonical.CountingOuterGround
public import TuringJump.Models.IndexedCohen.MovingConditions

/-! Exact transport from a forcing code proved equal to the literal indexed
Cohen condition set. The preorder is explicitly pinned before transporting
syntax or semantics; no alternate instance is silently identified. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.SemanticTransport
open SetForcing DefinabilityName DefinabilityName.CanonicalCollapse


theorem canonicalGraphName_of_conditionSet_eq (I P : ZFSet)
    (hP : P = Coding.conditionSet I) (S : Set ZFSet) (top seed : ZFSet)
    (o : Ordinal) {n : ℕ} (phi : CodedCohen.Formula (n+1)) (v : Fin n → ZFSet) :
    letI := Coding.indexedCohenPreorderOfEq I P hP
    canonicalGraphName (P := P) S top seed o phi v =
      canonicalGraphName (P := Coding.conditionSet I) S top seed o phi v := by
  subst P
  rfl

theorem canonicalFirstNameSemantics_of_conditionSet_eq (I P : ZFSet)
    (hP : P = Coding.conditionSet I) (M : ZFSet) (G : Set ZFSet)
    (top : CodedCondition P) (R seed : ZFSet) :
    letI := Coding.indexedCohenPreorderOfEq I P hP
    CanonicalFirstNameSemantics M G top R seed ↔
      CanonicalFirstNameSemantics M G (conditionEquivOfEq hP top) R seed := by
  subst P
  rfl

theorem fixedLogicalGroundProperties_of_conditionSet_eq (I P : ZFSet)
    (hP : P = Coding.conditionSet I) (M A : ZFSet) :
    letI := Coding.indexedCohenPreorderOfEq I P hP
    FixedLogicalGroundProperties (P := P) M A ↔
      FixedLogicalGroundProperties (P := Coding.conditionSet I) M A := by
  subst P
  rfl

end TuringJump.Models.IndexedCohen.SemanticTransport
