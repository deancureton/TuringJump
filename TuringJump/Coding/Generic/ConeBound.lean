module

public import TuringJump.Coding.Arithmetic.Genericity
public import TuringJump.Coding.Insertion.UniversalRequirements
public import TuringJump.Degrees.Jump
public import TuringJump.Cohen.MaskInfinite

/-! The actual insertion and oracle-removal argument for the cone bound.
The global double-jump bound is an explicit intermediary hypothesis; no
existence theorem for generic representation programs is asserted here. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree BinaryGeneric CohenInsertion

private theorem generic_doubleJump_bound {G : Set ℕ}
    (hg : ArithmeticallyCohenGeneric ∅ G) :
    jump (jump (ofSet G)) ≤ ofSet G ⊔ jump (jump ⊥) := by
  have he : ofSet (setJoin ∅ G) = ofSet G := by rw [← ofSet_sup, ofSet_empty]; exact sup_eq_right.mpr bot_le
  have hh := (ofSet_eq_iff _ _).mpr hg.doubleJump_join_equivalent
  rw [← jump_ofSet, ← jump_ofSet, he, ← ofSet_sup] at hh
  simpa only [← jump_ofSet, ofSet_empty, sup_comm] using le_of_eq hh

/-- Source 6.2.4: actual generic insertion removes the extra generic oracle
from the assumed global double-jump upper bound. -/
theorem cone_bound_of_doubleJump_bound
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (hbound : ∀ x, pi x ≤ jump (jump x)) :
    ∀ x, pi x ≤ x ⊔ jump (jump ⊥) := by
  let D := arithmeticRequirement (∅ : Set ℕ)
  have hd (n : ℕ) : Dense (D n) := wordDecision_dense _
  have ho (n : ℕ) : Open (D n) := wordDecision_open _
  let Q : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then D n.div2 else universalInsertionRequirements D n.div2
  have hqd (n : ℕ) : Dense (Q n) := by
    dsimp [Q]; cases n.bodd
    · exact universalInsertionRequirements_dense D hd ho _
    · exact hd _
  have hqo (n : ℕ) : Open (Q n) := by
    dsimp [Q]; cases n.bodd
    · exact universalInsertionRequirements_open D hd ho _
    · exact ho _
  intro x
  induction x using Quotient.inductionOn with | _ X =>
  change pi (ofSet X) ≤ ofSet X ⊔ jump (jump ⊥)
  obtain ⟨Y, hY⟩ : ∃ Y : Set ℕ, ofSet Y = pi (ofSet X) :=
    Quotient.inductionOn (pi (ofSet X)) (fun Y => ⟨Y,rfl⟩)
  rw [← hY, ← ofSet_empty, jump_ofSet, jump_ofSet, ofSet_sup]
  apply setReducible_of_all_generic_joins Y (setJoin X (setJump (setJump ∅))) Q hqd hqo
  intro G hG
  have hg : ArithmeticallyCohenGeneric ∅ G := arithmeticGeneric_of_meets _ _ (by
    intro n; simpa [Q] using hG (Nat.bit true n))
  have hi := meets_insertSet_of_meets_universalInsertionRequirements D G (by
    intro n; simpa [Q] using hG (Nat.bit false n))
  have hig : ArithmeticallyCohenGeneric ∅ (insertSet X G) :=
    arithmeticGeneric_of_meets _ _ (hi X)
  have he : ofSet (insertSet X G) ⊔ ofSet G = ofSet X ⊔ ofSet G :=
    (ofSet_eq_iff _ _).mpr (insertSet_join_equivalent X G
      (oddMask_infinite_of_generic (hg 0)))
  have hp : pi (ofSet X) ≤
      (ofSet (insertSet X G) ⊔ ofSet G) ⊔ jump (jump ⊥) := calc
    pi (ofSet X) ≤ pi (ofSet X ⊔ ofSet G) := pi.monotone le_sup_left
    _ = pi (ofSet (insertSet X G)) ⊔ pi (ofSet G) := by rw [← he, pi.map_sup]
    _ ≤ (ofSet (insertSet X G) ⊔ jump (jump ⊥)) ⊔
        (ofSet G ⊔ jump (jump ⊥)) :=
      sup_le_sup ((hbound _).trans (generic_doubleJump_bound hig))
        ((hbound _).trans (generic_doubleJump_bound hg))
    _ = _ := by ac_rfl
  rw [he] at hp
  change ofSet Y ≤ ofSet (setJoin (setJoin X (setJump (setJump ∅))) G)
  rw [← ofSet_sup, ← ofSet_sup, ← jump_ofSet, ← jump_ofSet, ofSet_empty, hY]
  exact hp.trans (le_of_eq (by ac_rfl))

/-- Applying the same cone bound to the inverse fixes every degree above 0''. -/
theorem fixed_above_doubleJump_bot_of_bounds
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (hbound : ∀ x, pi x ≤ jump (jump x))
    (hinv : ∀ x, pi.symm x ≤ jump (jump x)) :
    ∀ x, jump (jump ⊥) ≤ x → pi x = x := by
  intro x hx
  have hu := cone_bound_of_doubleJump_bound pi hbound x
  have hl := cone_bound_of_doubleJump_bound pi.symm hinv x
  rw [sup_eq_left.mpr hx] at hu hl
  exact le_antisymm hu (by simpa using pi.monotone hl)

end TuringJump.Coding
