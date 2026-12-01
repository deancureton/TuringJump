module

import TuringJump.Inversion.Recovery
public import TuringJump.Degrees.Jump

/-! Constructed jump inversion on the actual classical set-degree quotient. -/

@[expose] public section

namespace TuringJump.ClassicalDegree

/-- Every degree above `a′` is the jump of an actual degree above `a`. -/
theorem exists_jump_eq {a c : ClassicalDegree} (h : jump a ≤ c) :
    ∃ g : ClassicalDegree, a ≤ g ∧ jump g = c := by
  induction a using Quotient.inductionOn with | h A =>
  induction c using Quotient.inductionOn with | h C =>
  obtain ⟨G, hAG, hG⟩ := Inversion.friedberg_jump_inversion A C h
  exact ⟨ofSet G, hAG, (ofSet_eq_iff (setJump G) C).mpr hG⟩

/-- Two actual relative inversions give the double-jump inversion needed by
Shore–Slaman, without assuming arbitrary REA inversion. -/
theorem exists_doubleJump_eq {a c : ClassicalDegree} (h : jump (jump a) ≤ c) :
    ∃ g : ClassicalDegree, a ≤ g ∧ jump (jump g) = c := by
  obtain ⟨b, hab, hbc⟩ := exists_jump_eq h
  obtain ⟨g, hag, hgb⟩ := exists_jump_eq hab
  exact ⟨g, hag, by rw [hgb, hbc]⟩

end TuringJump.ClassicalDegree
