module

public import TuringJump.Coding.Native.InsertionFunctionalDescent
public import TuringJump.Coding.GenericPrograms.ArithmeticCylinder

/-! Arithmetic guard extraction from an actual five-point native seed. The full-generic seed is a
hypothesis. Its source action does not assert an action on a fixed old arithmetic source. -/
@[expose] public section
namespace TuringJump.Coding.InsertionFunctional
open ArithmeticCohen OracleArithmetic CohenInsertion Forcing ClassicalDegree

/-- One native seed supplies an actual finite arithmetic forcing condition.
All five actions concern this seed in one ideal; no global map is required. -/
theorem exists_forced_meet_of_native_seed
    (I : Order.Ideal ClassicalDegree) (rho : I ≃o I) (c : RelativeCode)
    (A Y G H : Set ℕ) (T : Set ℕ → Set ℕ)
    (mY : ofSet Y ∈ I) (mYG : ofSet (insertSet Y G) ∈ I) (mG : ofSet G ∈ I)
    (mYH : ofSet (insertSet Y H) ∈ I) (mH : ofSet H ∈ I)
    (hTriple : ArithmeticallyCohenGeneric A (setJoin Y (setJoin G H)))
    (hEvalYG : RelativeCode.eval (oracle (setJoin A (insertSet Y G))) c = oracle (T (insertSet Y G)))
    (hEvalG : RelativeCode.eval (oracle (setJoin A G)) c = oracle (T G))
    (hEvalYH : RelativeCode.eval (oracle (setJoin A (insertSet Y H))) c = oracle (T (insertSet Y H)))
    (hEvalH : RelativeCode.eval (oracle (setJoin A H)) c = oracle (T H))
    (hEvalY : RelativeCode.eval (oracle (setJoin A Y)) c = oracle (T Y))
    (hYG : ofSet (T (insertSet Y G)) = (rho ⟨ofSet (insertSet Y G), mYG⟩).val)
    (hG : ofSet (T G) = (rho ⟨ofSet G, mG⟩).val)
    (hYH : ofSet (T (insertSet Y H)) = (rho ⟨ofSet (insertSet Y H), mYH⟩).val)
    (hH : ofSet (T H) = (rho ⟨ofSet H, mH⟩).val)
    (hY : ofSet (T Y) = (rho ⟨ofSet Y, mY⟩).val) :
    ∃ p : List Bool, InitialSegment p (setReal (setJoin Y (setJoin G H))) ∧
      Forces A guardedPrincipalMeetFormula (imageIndices c) p := by
  have hMeet := native_image_insertions_principal_intersection I rho T Y G H
    mY mYG mG mYH mH (cohenGeneric_masks_of_arithmeticTriple hTriple) hYG hG hYH hH
  rw [← hY] at hMeet
  have he := (eval_image_principalMeet c A Y G H T
    hEvalYG hEvalG hEvalYH hEvalH hEvalY).mpr hMeet
  exact (eval_iff_exists_initialSegment_forces A _ hTriple
    guardedPrincipalMeetFormula (imageIndices c)).mp he

/-- The extracted guard supplies source totality at every arithmetic-generic
triple extending it, without any source image assumption at that new triple. -/
theorem totalBinary_source_of_forced_guard (c : RelativeCode) (A Y G H : Set ℕ)
    (hTriple : ArithmeticallyCohenGeneric A (setJoin Y (setJoin G H)))
    (p : List Bool) (hp : InitialSegment p (setReal (setJoin Y (setJoin G H))))
    (hf : Forces A guardedPrincipalMeetFormula (imageIndices c) p) :
    TotalBinary (setJoin A Y) (Encodable.encode c) := by
  exact totalBinary_source_of_guard c A Y G H
    (forces_sound_on_arithmeticGeneric A _ hTriple
      guardedPrincipalMeetFormula (imageIndices c) hp hf)

end TuringJump.Coding.InsertionFunctional
