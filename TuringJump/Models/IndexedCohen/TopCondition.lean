module

public import TuringJump.Models.IndexedCohen.NameSupport
public import TuringJump.Models.Canonical.DefinableGraphName

/-! The top condition of indexed Cohen forcing. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open TuringJump.Models


/-- The actual empty finite graph is a greatest original Cohen condition,
even for an empty coordinate set. -/
noncomputable def cohenTop (I : ZFSet) : CodedCondition (conditionSet I) :=
  orderEquiv I (⊤ : Condition I)

theorem le_cohenTop (I : ZFSet) (p : CodedCondition (conditionSet I)) : p ≤ cohenTop I := by
  obtain ⟨q,rfl⟩ := (orderEquiv I).surjective p
  exact (orderEquiv I).monotone le_top


end TuringJump.Models.IndexedCohen.Coding
