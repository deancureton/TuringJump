module

public import TuringJump.Models.SourcePrograms.SelectedSourceCompanionRealization
public import TuringJump.Models.SourcePrograms.SourceSeedProgramImages
public import TuringJump.Coding.ArithmeticCohen.Prefix

/-! Compile the actual fixed-source companion realization and a finite
arithmetic guard. The later source point action is derived from the forced
meet; no countable-domain representation assumption is introduced. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder FirstOrder.Language SetForcing ClassicalDegree IndexedCohen IndexedCohen.Coding
open TuringJump.Forcing TuringJump.Coding CohenInsertion ZFNativeDegreeIdeal
open ArithmeticCohen OracleArithmetic InsertionFunctional BinaryGeneric

/-- The arithmetic guard gives totality at the source; the four companion
images identify its degree with the original image. -/
theorem selected_source_point_of_guard_and_companions
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi)
    (Y : Set ℕ) (p : List Bool)
    (hf : ArithmeticCohen.Forces (jumpOracle 5 W.B) guardedPrincipalMeetFormula (imageIndices W.code) p)
    (hOutcome : SelectedSourceCompanionOutcome W Y p) :
    TotalBinary (setJoin (jumpOracle 5 W.B) Y) (Encodable.encode W.code) ∧
      ofSet (functionalOutput (jumpOracle 5 W.B) W.code Y) = pi (ofSet Y) := by
  obtain ⟨N,hN,hZF,hw,sigma,G,H,hPrefix,hTriple,hRelative,mY,hY,_,_,hFour⟩ := hOutcome
  obtain ⟨mG,_,hEvalG,hG⟩ := hFour G (Or.inl rfl)
  obtain ⟨mH,_,hEvalH,hH⟩ := hFour H (Or.inr (Or.inl rfl))
  obtain ⟨mYG,_,hEvalYG,hYG⟩ := hFour (insertSet Y G) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨mYH,_,hEvalYH,hYH⟩ := hFour (insertSet Y H) (Or.inr (Or.inr (Or.inr rfl)))
  have hTotal := totalBinary_source_of_forced_guard W.code (jumpOracle 5 W.B) Y G H hTriple p hPrefix hf
  have hEvalY := eval_functionalOutput (jumpOracle 5 W.B) Y W.code hTotal
  have hNative := native_source_degree_of_forced_meet (nativeIdeal hN hZF hw) sigma W.code
    (jumpOracle 5 W.B) Y G H (functionalOutput (jumpOracle 5 W.B) W.code)
    mY mYG mG mYH mH hTriple hEvalYG hEvalG hEvalYH hEvalH hEvalY hYG hG hYH hH p hPrefix hf
  exact ⟨hTotal,hNative.trans hY⟩

/-- Actual later realization supplies every companion premise for a compatible
arithmetic source. Only the finite guard remains an initial-seed obligation. -/
theorem selected_source_arithmetic_cylinder_of_guard
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi)
    (p : List Bool)
    (hf : ArithmeticCohen.Forces (jumpOracle 5 W.B) guardedPrincipalMeetFormula (imageIndices W.code) p) :
    ∀ Y : Set ℕ, ArithmeticallyCohenGeneric (jumpOracle 5 W.B) Y →
      InitialSegment (evenWord p) (setReal Y) →
      TotalBinary (setJoin (jumpOracle 5 W.B) Y) (Encodable.encode W.code) ∧
        ofSet (functionalOutput (jumpOracle 5 W.B) W.code Y) = pi (ofSet Y) := by
  intro Y hY hp
  exact selected_source_point_of_guard_and_companions W Y p hf
    (exists_selectedSourceCompanionRealization W Y hY p hp)

/-- Prefix compilation absorbs a proved arithmetic cylinder with one code.
The base remains exactly A and no new companion image laws are required. -/
theorem compile_actual_arithmetic_cylinder
    (pi : ClassicalDegree ≃o ClassicalDegree) (A : Set ℕ) (c : RelativeCode)
    (p : List Bool)
    (hCylinder : ∀ Y : Set ℕ, ArithmeticallyCohenGeneric A Y →
      InitialSegment p (setReal Y) → TotalBinary (setJoin A Y) (Encodable.encode c) ∧
        ofSet (functionalOutput A c Y) = pi (ofSet Y)) :
    ∀ Y : Set ℕ, ArithmeticallyCohenGeneric A Y →
      TotalBinary (setJoin A Y) (Encodable.encode (prependFunctionalCode p c)) ∧
        ofSet (indexedSet (setJoin A Y) (Encodable.encode (prependFunctionalCode p c))) = pi (ofSet Y) := by
  intro Y hY
  obtain ⟨hTotal,hDegree⟩ := hCylinder (prependSet p Y) (hY.prependSet p)
    (by intro i hi; simp [setReal_prependSet,hi])
  have hEval : RelativeCode.eval (oracle (setJoin A Y)) (prependFunctionalCode p c) =
      oracle (functionalOutput A c (prependSet p Y)) :=
    (eval_prependFunctionalCode p c A Y).trans (eval_functionalOutput _ _ _ hTotal)
  obtain ⟨hBinary,hSet⟩ := totalBinary_indexedSet_of_eval _ _ _ hEval
  refine ⟨hBinary,?_⟩
  rw [hSet,hDegree,ofSet_prependSet]

/-- With an actually extracted initial guard, the same selected program works
on all arithmetic generics after a fixed finite-prefix compilation. -/
theorem selected_source_arithmetic_program_of_guard
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi)
    (p : List Bool)
    (hf : ArithmeticCohen.Forces (jumpOracle 5 W.B) guardedPrincipalMeetFormula (imageIndices W.code) p) :
    ∀ Y : Set ℕ, ArithmeticallyCohenGeneric (jumpOracle 5 W.B) Y →
      TotalBinary (setJoin (jumpOracle 5 W.B) Y)
        (Encodable.encode (prependFunctionalCode (evenWord p) W.code)) ∧
        ofSet (indexedSet (setJoin (jumpOracle 5 W.B) Y)
          (Encodable.encode (prependFunctionalCode (evenWord p) W.code))) = pi (ofSet Y) :=
  compile_actual_arithmetic_cylinder pi (jumpOracle 5 W.B) W.code (evenWord p)
    (selected_source_arithmetic_cylinder_of_guard W p hf)



/-- The actual five-action seed extracts the guard for this same fixed source
program. Its actual later realizations then give an arithmetic program. -/
theorem SelectedSourceProgram.exists_arithmetic_generic_program
    {p0 : CodedCondition (conditionSet (columnIndexSet realColumnBase))}
    {pi : ClassicalDegree ≃o ClassicalDegree} (W : SelectedSourceProgram p0 pi) :
    ∃ c : RelativeCode, ∀ Y : Set ℕ, ArithmeticallyCohenGeneric (jumpOracle 5 W.B) Y →
      TotalBinary (setJoin (jumpOracle 5 W.B) Y) (Encodable.encode c) ∧
        ofSet (indexedSet (setJoin (jumpOracle 5 W.B) Y) (Encodable.encode c)) = pi (ofSet Y) := by
  obtain ⟨p,hp⟩ := W.exists_arithmetic_guard
  exact ⟨prependFunctionalCode (evenWord p) W.code,
    selected_source_arithmetic_program_of_guard W p hp⟩

/-- Source 5.1.2: every original degree-order automorphism has an actually
constructed arithmetic-generic program. Both the source witness and its finite
guard are selected before Y; no representation or realization hypothesis is
supplied. This is a prerequisite to, not the final jump-defining formula. -/
theorem exists_arithmetic_generic_program (pi : ClassicalDegree ≃o ClassicalDegree) :
    ∃ (A : Set ℕ) (c : RelativeCode), ∀ Y : Set ℕ, ArithmeticallyCohenGeneric A Y →
      TotalBinary (setJoin A Y) (Encodable.encode c) ∧
        ofSet (indexedSet (setJoin A Y) (Encodable.encode c)) = pi (ofSet Y) := by
  obtain ⟨W⟩ := selectedSourceProgram_nonempty (cohenTop (columnIndexSet realColumnBase)) pi
  obtain ⟨c,hc⟩ := W.exists_arithmetic_generic_program
  exact ⟨jumpOracle 5 W.B,c,hc⟩

end TuringJump.Models.DefinabilityName.CanonicalCollapse
