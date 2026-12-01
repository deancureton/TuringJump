module

public import TuringJump.Models.Canonical.HierarchyNameCollapse
public import TuringJump.Models.Moving.RankBounds

/-! Closure operators for hierarchy names in a moving ground, and retention
of the initial name under the resulting collapse. -/

@[expose] public section
namespace TuringJump.Models.DefinabilityName.CanonicalCollapse
open FirstOrder
variable {P : ZFSet} [Preorder (CodedCondition P)]

noncomputable def hierarchyGroundFunctions
    (extra : ℕ → ZFSet → ZFSet → ZFSet) (k : ℕ) : ZFSet → ZFSet → ZFSet :=
  if k % 2 = 0 then hierarchyCollapseFunctions (P := P) (k/2) else extra (k/2)

@[simp] theorem hierarchyGroundFunctions_even (extra : ℕ → ZFSet → ZFSet → ZFSet) (k) :
    hierarchyGroundFunctions (P := P) extra (2*k) = hierarchyCollapseFunctions (P := P) k := by
  simp [hierarchyGroundFunctions]

@[simp] theorem hierarchyGroundFunctions_odd (extra : ℕ → ZFSet → ZFSet → ZFSet) (k) :
    hierarchyGroundFunctions (P := P) extra (2*k+1) = extra k := by
  simp [hierarchyGroundFunctions,Nat.add_div]

/-- The entire hierarchy family is literally present in the chosen expansion. -/
theorem movingZfcHierarchy_contains
    (extra : ℕ → ZFSet → ZFSet → ZFSet) :
    ∀ k, ∃ j, ∀ a b,
      SetForcing.movingZfcHullFunctions (P := P) (hierarchyGroundFunctions (P := P) extra) j a b =
        hierarchyCollapseFunctions (P := P) k a b := by
  intro k
  refine ⟨8*k+3,?_⟩
  intro a b
  have he : 8*k+3 = 2*(2*(2*k)+1)+1 := by omega
  rw [he,SetForcing.movingZfcHullFunctions,SetForcing.operatorHullFunctions_odd,
    SetForcing.movingZfcExtraFunctions_odd,hierarchyGroundFunctions_even]


end TuringJump.Models.DefinabilityName.CanonicalCollapse
