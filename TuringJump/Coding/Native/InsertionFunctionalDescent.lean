module

public import TuringJump.Coding.Insertion.FunctionalPrincipalMeet
public import TuringJump.Coding.Insertion.AutomorphismMeet

/-! Source 5.4--5.5 comparison inside one actual degree ideal. -/
@[expose] public section
namespace TuringJump.Coding.InsertionFunctional
open ArithmeticCohen OracleArithmetic CohenInsertion Forcing ClassicalDegree

/-- Ideal closure constructs the join; its image is the ambient join of images. -/
theorem native_map_sup (I : Order.Ideal ClassicalDegree) (rho : I ≃o I)
    (a b : I) :
    (rho ⟨a.val ⊔ b.val, I.sup_mem a.property b.property⟩).val =
      (rho a).val ⊔ (rho b).val := by
  let s : I := ⟨(rho a).val ⊔ (rho b).val, I.sup_mem (rho a).property (rho b).property⟩
  have ha : a ≤ rho.symm s := by
    have h : rho a ≤ s := by change (rho a).val ≤ (rho a).val ⊔ (rho b).val; exact le_sup_left
    simpa using rho.symm.monotone h
  have hb : b ≤ rho.symm s := by
    have h : rho b ≤ s := by change (rho b).val ≤ (rho a).val ⊔ (rho b).val; exact le_sup_right
    simpa using rho.symm.monotone h
  apply le_antisymm
  · have h : (⟨a.val ⊔ b.val, I.sup_mem a.property b.property⟩ : I) ≤ rho.symm s := by
      change a.val ⊔ b.val ≤ (rho.symm s).val
      exact sup_le ha hb
    have h' := rho.monotone h
    rw [rho.apply_symm_apply] at h'
    exact h'
  · apply sup_le
    · apply rho.monotone
      change a.val ≤ a.val ⊔ b.val
      exact le_sup_left
    · apply rho.monotone
      change b.val ≤ a.val ⊔ b.val
      exact le_sup_right

/-- Ambient common lower bounds are in the ideal by downward closure, so the
inverse of the actual ideal automorphism suffices. -/
theorem native_image_insertions_principal_intersection
    (I : Order.Ideal ClassicalDegree) (rho : I ≃o I)
    (T : Set ℕ → Set ℕ) (Y G H : Set ℕ)
    (hY : ofSet Y ∈ I) (hYG : ofSet (insertSet Y G) ∈ I) (hG : ofSet G ∈ I)
    (hYH : ofSet (insertSet Y H) ∈ I) (hH : ofSet H ∈ I)
    (hg : CohenGeneric Y (setJoin G H))
    (aYG : ofSet (T (insertSet Y G)) = (rho ⟨_, hYG⟩).val)
    (aG : ofSet (T G) = (rho ⟨_, hG⟩).val)
    (aYH : ofSet (T (insertSet Y H)) = (rho ⟨_, hYH⟩).val)
    (aH : ofSet (T H) = (rho ⟨_, hH⟩).val) :
    Set.Iic (ofSet (setJoin (T (insertSet Y G)) (T G))) ∩
      Set.Iic (ofSet (setJoin (T (insertSet Y H)) (T H))) =
        Set.Iic (rho ⟨ofSet Y, hY⟩).val := by
  let l : I := ⟨ofSet (insertSet Y G) ⊔ ofSet G, I.sup_mem hYG hG⟩
  let r : I := ⟨ofSet (insertSet Y H) ⊔ ofSet H, I.sup_mem hYH hH⟩
  have hl : ofSet (setJoin (T (insertSet Y G)) (T G)) = (rho l).val := by
    rw [← ofSet_sup, aYG, aG, ← native_map_sup]
  have hr : ofSet (setJoin (T (insertSet Y H)) (T H)) = (rho r).val := by
    rw [← ofSet_sup, aYH, aH, ← native_map_sup]
  rw [hl, hr]
  ext x
  change (x ≤ _ ∧ x ≤ _) ↔ x ≤ _
  constructor
  · intro hx
    let z : I := ⟨x, I.lower hx.1 (rho l).property⟩
    have hz : (rho.symm z).val ≤ ofSet Y := by
      apply (common_lower_insertion_degrees_iff hg _).mp
      change (rho.symm z).val ≤ l.val ∧ (rho.symm z).val ≤ r.val
      have ht := And.intro (rho.symm.monotone (show z ≤ rho l from hx.1))
          (rho.symm.monotone (show z ≤ rho r from hx.2))
      simpa using ht
    have := rho.monotone (show rho.symm z ≤ ⟨ofSet Y, hY⟩ from hz)
    change z ≤ rho ⟨ofSet Y, hY⟩
    simpa using this
  · intro hx
    have hy := (common_lower_insertion_degrees_iff hg (ofSet Y)).mpr le_rfl
    have hl' := rho.monotone (show (⟨ofSet Y, hY⟩ : I) ≤ l from by
      change ofSet Y ≤ ofSet (insertSet Y G) ⊔ ofSet G
      simpa only [← ofSet_sup] using hy.1)
    have hr' := rho.monotone (show (⟨ofSet Y, hY⟩ : I) ≤ r from by
      change ofSet Y ≤ ofSet (insertSet Y H) ⊔ ofSet H
      simpa only [← ofSet_sup] using hy.2)
    exact ⟨hx.trans hl', hx.trans hr'⟩

/-- Four companion point actions and an actual forced meet identify the source image. The source
point action is the conclusion, never an added premise. -/
theorem native_source_degree_of_forced_meet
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
    (σ : List Bool) (hσ : InitialSegment σ (setReal (setJoin Y (setJoin G H))))
    (hf : Forces A guardedPrincipalMeetFormula (imageIndices c) σ) :
    ofSet (T Y) = (rho ⟨ofSet Y, mY⟩).val := by
  have heval := forces_sound_on_arithmeticGeneric A _ hTriple
    guardedPrincipalMeetFormula (imageIndices c) hσ hf
  have hMeet := (eval_image_principalMeet c A Y G H T
    hEvalYG hEvalG hEvalYH hEvalH hEvalY).mp heval
  have hImage := native_image_insertions_principal_intersection I rho T Y G H mY mYG mG mYH mH
    (cohenGeneric_masks_of_arithmeticTriple hTriple) hYG hG hYH hH
  have hIic : Set.Iic (ofSet (T Y)) = Set.Iic ((rho ⟨ofSet Y, mY⟩).val) := hMeet.symm.trans hImage
  apply le_antisymm
  · change ofSet (T Y) ∈ Set.Iic ((rho ⟨ofSet Y, mY⟩).val)
    rw [← hIic]
    exact Set.mem_Iic.mpr (le_refl (ofSet (T Y)))
  · change (rho ⟨ofSet Y, mY⟩).val ∈ Set.Iic (ofSet (T Y))
    rw [hIic]
    exact Set.mem_Iic.mpr (le_refl ((rho ⟨ofSet Y, mY⟩).val))



end TuringJump.Coding.InsertionFunctional
