module

public import TuringJump.Coding.Clocks.OrdinaryGrowth

/-! The actual four-clock comparison real is below the image of the original
fourfold join. Representatives of the four image degrees are constructed from
the quotient; no uniform choice of image programs is assumed. This bound does
not assert genericity of the comparison real or the extraction theorem. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion

/-- Lift a computation from every representative of an image degree to an
oracle whose degree bounds that image. -/
theorem computableIn_of_image_le
    (pi : ClassicalDegree ≃o ClassicalDegree) (H Y : Set ℕ) (f : ℕ → ℕ)
    (hf : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H) → ComputableIn {oracle Z} f)
    (hY : pi (ofSet H) ≤ ofSet Y) : ComputableIn {oracle Y} f := by
  obtain ⟨Z,hZ⟩ := Quotient.exists_rep (pi (ofSet H))
  have hrep : ofSet Z = pi (ofSet H) := hZ
  exact TuringReducible.trans (hf Z hrep)
    ((ofSet_le_iff Z Y).mp (hrep ▸ hY))

/-- Each actual clock can use its own image representative. All four
computations then lift to every representative of the original joined image. -/
theorem clockReal_reducible_original_image
    (pi : ClassicalDegree ≃o ClassicalDegree) (H₀ H₁ H₂ H₃ Y : Set ℕ)
    (f₀ f₁ f₂ f₃ : ℕ → ℕ)
    (h₀ : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H₀) → ComputableIn {oracle Z} f₀)
    (h₁ : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H₁) → ComputableIn {oracle Z} f₁)
    (h₂ : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H₂) → ComputableIn {oracle Z} f₂)
    (h₃ : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H₃) → ComputableIn {oracle Z} f₃)
    (hY : ofSet Y = pi (ofSet (setJoin H₀ (setJoin H₁ (setJoin H₂ H₃))))) :
    SetReducible (clockReal f₀ f₁ f₂ f₃) Y := by
  have hproj₀ := setReducible_setJoin_left H₀ (setJoin H₁ (setJoin H₂ H₃))
  have htail := setReducible_setJoin_right H₀ (setJoin H₁ (setJoin H₂ H₃))
  have hproj₁ := (setReducible_setJoin_left H₁ (setJoin H₂ H₃)).trans htail
  have htail₂ := (setReducible_setJoin_right H₁ (setJoin H₂ H₃)).trans htail
  have hproj₂ := (setReducible_setJoin_left H₂ H₃).trans htail₂
  have hproj₃ := (setReducible_setJoin_right H₂ H₃).trans htail₂
  have lift (H : Set ℕ) (f : ℕ → ℕ)
      (hf : ∀ Z : Set ℕ, ofSet Z = pi (ofSet H) → ComputableIn {oracle Z} f)
      (hp : SetReducible H (setJoin H₀ (setJoin H₁ (setJoin H₂ H₃)))) :
      ComputableIn {oracle Y} f := by
    apply computableIn_of_image_le pi H Y f hf
    rw [hY]
    exact pi.monotone ((ofSet_le_iff _ _).mpr hp)
  exact computableIn_clockReal (lift H₀ f₀ h₀ hproj₀) (lift H₁ f₁ h₁ hproj₁)
    (lift H₂ f₂ h₂ hproj₂) (lift H₃ f₃ h₃ hproj₃)


end TuringJump.Coding
