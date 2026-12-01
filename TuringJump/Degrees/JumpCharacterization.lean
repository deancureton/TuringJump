module

import TuringJump.Forcing.JumpJoin
import TuringJump.Degrees.JumpJoin
public import TuringJump.Degrees.Join
public import TuringJump.Degrees.Jump

/-! # The unconditional Shore–Slaman order characterization of the jump

This proves the mathematical characterization using the actual double-jump
operation. Elimination of that operation uses a parameter-free pure-order definition of the double
jump.
-/

@[expose] public section

namespace TuringJump.ClassicalDegree

/-- The actual forcing construction supplies the required quotient witness. -/
theorem exists_doubleJump_le_sup_of_not_le_jump {x a : ClassicalDegree}
    (h : ¬ a ≤ jump x) :
    ∃ g : ClassicalDegree, x ≤ g ∧ jump (jump g) ≤ a ⊔ g := by
  induction x using Quotient.inductionOn with | h X =>
  induction a using Quotient.inductionOn with | h A =>
  obtain ⟨G,hX,hG,_⟩ := TuringJump.exists_doubleJump_below_join X A h
  exact ⟨ofSet G,hX,hG⟩

/-- Failure to lie below x' actually joins a degree above x to its double jump. -/
theorem exists_sup_eq_doubleJump_of_not_le_jump {x a : ClassicalDegree}
    (h : ¬ a ≤ jump x) :
    ∃ g : ClassicalDegree, x ≤ g ∧ a ⊔ g = jump (jump g) := by
  obtain ⟨g,hx,hg⟩ := exists_doubleJump_le_sup_of_not_le_jump h
  obtain ⟨d,hgd,hd⟩ := exists_sup_eq_doubleJump_of_doubleJump_le_sup hg
  exact ⟨d,le_trans hx hgd,hd⟩

/-- The no-double-jump-join relation is exactly the lower cone of x'. -/
theorem le_jump_iff_no_doubleJump_join (x a : ClassicalDegree) :
    a ≤ jump x ↔ ∀ g : ClassicalDegree, x ≤ g → a ⊔ g ≠ jump (jump g) := by
  constructor
  · intro ha g hx
    exact sup_ne_doubleJump_of_le_jump ha hx
  · intro hn
    by_contra ha
    obtain ⟨g,hx,hg⟩ := exists_sup_eq_doubleJump_of_not_le_jump ha
    exact hn g hx hg

/-- Source Theorem 1.15 on the intended classical set-degree domain. -/
theorem jump_eq_iff_greatest_no_doubleJump_join (x y : ClassicalDegree) :
    y = jump x ↔
      (∀ g : ClassicalDegree, x ≤ g → y ⊔ g ≠ jump (jump g)) ∧
      ∀ z : ClassicalDegree,
        (∀ g : ClassicalDegree, x ≤ g → z ⊔ g ≠ jump (jump g)) → z ≤ y := by
  constructor
  · rintro rfl
    exact ⟨(le_jump_iff_no_doubleJump_join x (jump x)).mp le_rfl,
      fun z hz => (le_jump_iff_no_doubleJump_join x z).mpr hz⟩
  · rintro ⟨hy,hgreatest⟩
    exact le_antisymm ((le_jump_iff_no_doubleJump_join x y).mpr hy)
      (hgreatest (jump x) ((le_jump_iff_no_doubleJump_join x (jump x)).mp le_rfl))

end TuringJump.ClassicalDegree
