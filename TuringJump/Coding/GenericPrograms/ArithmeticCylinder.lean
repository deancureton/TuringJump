module

public import TuringJump.Coding.Insertion.FunctionalPrincipalMeet
public import TuringJump.Coding.Insertion.AutomorphismMeet
public import TuringJump.Coding.ArithmeticCohen.Fibers
public import TuringJump.Coding.Insertion.UniversalRequirements

/-! Arithmetic-cylinder extension of an original functional already realizing a given automorphism
on a countable dense domain. That original realization is an explicit input, not constructed or
claimed for arbitrary automorphisms. -/
@[expose] public section
namespace TuringJump.Coding.InsertionFunctional
open OracleArithmetic ArithmeticCohen CohenInsertion BinaryGeneric Forcing ClassicalDegree

noncomputable def functionalOutput (A : Set ℕ) (c : RelativeCode) (Y : Set ℕ) : Set ℕ :=
  indexedSet (setJoin A Y) (Encodable.encode c)

theorem eval_functionalOutput (A Y : Set ℕ) (c : RelativeCode)
    (h : TotalBinary (setJoin A Y) (Encodable.encode c)) :
    RelativeCode.eval (oracle (setJoin A Y)) c = oracle (functionalOutput A c Y) := by
  simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode,functionalOutput] using
    evalNat_eq_oracle_indexedSet (setJoin A Y) (Encodable.encode c) h

/-- This equality holds even when the original functional is partial. -/
theorem eval_sourceImageCode_raw (c : RelativeCode) (A Y G H : Set ℕ) :
    RelativeCode.eval (oracle (setJoin A (setJoin Y (setJoin G H)))) (sourceImageCode c) =
      RelativeCode.eval (oracle (setJoin A Y)) c := by
  rw [sourceImageCode,RelativeCode.eval_subst,
    eval_joinPrograms _ _ _ A Y (eval_baseCode A Y G H) (eval_sourceCode A Y G H)]

theorem totalBinary_source_of_guard (c : RelativeCode) (A Y G H : Set ℕ)
    (hf : guardedPrincipalMeetFormula.eval
      (PrimitiveCode.eval (characteristic (setJoin A (setJoin Y (setJoin G H)))))
      (characteristic (setJoin A (setJoin Y (setJoin G H)))) (imageIndices c)) :
    TotalBinary (setJoin A Y) (Encodable.encode c) := by
  have ht := ((eval_guardedPrincipalMeetFormula _ _).mp hf).2.2.1
  have he : RelativeCode.evalNat (oracle (setJoin A (setJoin Y (setJoin G H))))
      (Encodable.encode (sourceImageCode c)) =
        RelativeCode.evalNat (oracle (setJoin A Y)) (Encodable.encode c) := by
    simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using eval_sourceImageCode_raw c A Y G H
  change TotalBinary _ (Encodable.encode (sourceImageCode c)) at ht
  unfold TotalBinary at ht ⊢
  simpa only [he] using ht


end TuringJump.Coding.InsertionFunctional
