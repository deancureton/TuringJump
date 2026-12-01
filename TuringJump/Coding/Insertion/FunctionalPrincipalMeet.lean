module

public import TuringJump.Coding.Insertion.FunctionalPrograms
public import TuringJump.Coding.ArithmeticCohen.PrincipalMeet

/-! One original arithmetic instance for the five source5.5 functional calls. -/
@[expose] public section
namespace TuringJump.Coding.InsertionFunctional
open OracleArithmetic ArithmeticCohen CohenInsertion Forcing

/-- All three indices precede every original input real. -/
noncomputable def imageIndices (c : RelativeCode) : Fin 3 → ℕ :=
  ![Encodable.encode (leftImageCode c),Encodable.encode (rightImageCode c),
    Encodable.encode (sourceImageCode c)]

/-- Actual total characteristic computation gives the original index guard and the exact original
output set, without assuming a presentation. -/
theorem totalBinary_indexedSet_of_eval (D X : Set ℕ) (c : RelativeCode)
    (hc : RelativeCode.eval (oracle D) c = oracle X) :
    TotalBinary D (Encodable.encode c) ∧ indexedSet D (Encodable.encode c) = X := by
  have he : RelativeCode.evalNat (oracle D) (Encodable.encode c) = oracle X := by
    simpa only [RelativeCode.evalNat,RelativeCode.ofNat_encode] using hc
  constructor
  · intro n
    classical
    by_cases hn : n ∈ X
    · exact ⟨true,by simp [he,oracle,characteristic,hn,Bool.toNat]⟩
    · exact ⟨false,by simp [he,oracle,characteristic,hn,Bool.toNat]⟩
  · ext n
    simp only [indexedSet,Set.mem_ofPred_eq,he,mem_oracle_iff,
      eq_comm (a := 1),characteristic_eq_one_iff]

/-- The original fixed numeric formula tests precisely source5.5 for the same five original
functional outputs. No genericity or infinite-mask premise. -/
theorem eval_image_principalMeet (c : RelativeCode) (A Y G H : Set ℕ)
    (T : Set ℕ → Set ℕ)
    (hYG : RelativeCode.eval (oracle (setJoin A (insertSet Y G))) c = oracle (T (insertSet Y G)))
    (hG : RelativeCode.eval (oracle (setJoin A G)) c = oracle (T G))
    (hYH : RelativeCode.eval (oracle (setJoin A (insertSet Y H))) c = oracle (T (insertSet Y H)))
    (hH : RelativeCode.eval (oracle (setJoin A H)) c = oracle (T H))
    (hY : RelativeCode.eval (oracle (setJoin A Y)) c = oracle (T Y)) :
    guardedPrincipalMeetFormula.eval
      (PrimitiveCode.eval (characteristic (setJoin A (setJoin Y (setJoin G H)))))
      (characteristic (setJoin A (setJoin Y (setJoin G H)))) (imageIndices c) ↔
      Set.Iic (ClassicalDegree.ofSet (setJoin (T (insertSet Y G)) (T G))) ∩
        Set.Iic (ClassicalDegree.ofSet (setJoin (T (insertSet Y H)) (T H))) =
          Set.Iic (ClassicalDegree.ofSet (T Y)) := by
  obtain ⟨h₀,e₀⟩ := totalBinary_indexedSet_of_eval _ _ _ (eval_leftImageCode c A Y G H _ _ hYG hG)
  obtain ⟨h₁,e₁⟩ := totalBinary_indexedSet_of_eval _ _ _ (eval_rightImageCode c A Y G H _ _ hYH hH)
  obtain ⟨h₂,e₂⟩ := totalBinary_indexedSet_of_eval _ _ _ (eval_sourceImageCode c A Y G H _ hY)
  rw [eval_guardedPrincipalMeetFormula]
  simp [imageIndices,h₀,h₁,h₂,e₀,e₁,e₂]


end TuringJump.Coding.InsertionFunctional
