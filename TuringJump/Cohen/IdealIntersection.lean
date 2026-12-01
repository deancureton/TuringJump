module

public import TuringJump.Cohen.MaskInfinite
public import TuringJump.Cohen.Removal

/-! Actual relative minimal pairs and the source insertion ideal intersection.
All statements concern the original characteristic-oracle reducibility. -/

@[expose] public section
namespace TuringJump

/-- Relative Cohen factors have no new common lower degree over their base. -/
theorem CohenGeneric.common_lower_reducible {A G H X : Set ℕ}
    (hg : CohenGeneric A (setJoin G H))
    (hG : SetReducible X (setJoin A G)) (hH : SetReducible X (setJoin A H)) :
    SetReducible X A :=
  hg.join_right_relative.remove_oracle hG (setReducible_setJoin_left _ _) hH


namespace CohenInsertion

/-- The source ideal intersection (5.2)-(5.3) is realized by the actual insertion
operator, for every original real Y and mutually generic oracle factors. -/
theorem common_lower_insertions_iff {Y G H X : Set ℕ}
    (hg : TuringJump.CohenGeneric Y (setJoin G H)) :
    (SetReducible X (setJoin (insertSet Y G) G) ∧
      SetReducible X (setJoin (insertSet Y H) H)) ↔ SetReducible X Y := by
  have hG := insertSet_join_equivalent Y G (oddMask_infinite_of_generic hg.join_left)
  have hH := insertSet_join_equivalent Y H (oddMask_infinite_of_generic hg.join_right)
  constructor
  · rintro ⟨hxG,hxH⟩
    exact hg.common_lower_reducible (hxG.trans hG.1) (hxH.trans hH.1)
  · intro h
    exact ⟨h.trans ((setReducible_setJoin_left _ _).trans hG.2),
      h.trans ((setReducible_setJoin_left _ _).trans hH.2)⟩

end CohenInsertion
end TuringJump
