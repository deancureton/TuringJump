module

public import TuringJump.Models.SetForcing.Atomic
public import TuringJump.Models.ForcingNames.Bounds

/-! Smallness of the type of conditions in a set-coded forcing notion. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

universe u

/-- Original set-coded conditions are small in their original set universe. -/
theorem codedCondition_small (P : ZFSet.{u}) : Small.{u} (CodedCondition P) :=
  small_of_injective (f := fun p : CodedCondition P => (⟨p.val,p.mem⟩ : P)) (by
    intro p q h
    exact CodedCondition.ext (congrArg Subtype.val h))

end TuringJump.Models.SetForcing
