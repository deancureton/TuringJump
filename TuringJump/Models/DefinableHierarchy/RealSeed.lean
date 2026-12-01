module

public import TuringJump.Models.DefinableHierarchy.Basic

/-! Actual transitive seeds retaining an entire given collection of reals as an
object, and the external definability stages built from those seeds. No
identification with an internal L(R), or inner-model axiom claim, is made here. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets

/-- The transitive seed retains the real collection and omega as objects, their
members, and all standard numerals. -/
noncomputable def realSeed (R : ZFSet) : ZFSet :=
  insert R (insert omega.value (R ∪ omega.value))

@[simp] theorem mem_realSeed (R x : ZFSet) :
    x ∈ realSeed R ↔ x = R ∨ x = omega.value ∨ x ∈ R ∨ x ∈ omega.value := by
  simp only [realSeed,ZFSet.mem_insert_iff,ZFSet.mem_union]

theorem collection_mem_realSeed (R : ZFSet) : R ∈ realSeed R := by simp

theorem omega_mem_realSeed (R : ZFSet) : omega.value ∈ realSeed R := by simp

theorem collection_subset_realSeed (R : ZFSet) : R ⊆ realSeed R := by
  intro x hx
  exact (mem_realSeed R x).mpr (Or.inr (Or.inr (Or.inl hx)))

theorem omega_subset_realSeed (R : ZFSet) : omega.value ⊆ realSeed R := by
  intro x hx
  exact (mem_realSeed R x).mpr (Or.inr (Or.inr (Or.inr hx)))

theorem transitive_omega : omega.value.IsTransitive := by
  change Ordinal.omega0.toZFSet.IsTransitive
  exact (ZFSet.isOrdinal_toZFSet _).1

theorem transitive_realSeed {R : ZFSet} (hR : R ⊆ ZFSet.powerset omega.value) :
    (realSeed R).IsTransitive := by
  intro x hx y hy
  rcases (mem_realSeed R x).mp hx with rfl | rfl | hx | hx
  · exact collection_subset_realSeed _ hy
  · exact omega_subset_realSeed R hy
  · exact omega_subset_realSeed R ((ZFSet.mem_powerset.mp (hR hx)) hy)
  · exact omega_subset_realSeed R (transitive_omega x hx hy)


/-- Actual transfinite stages for the whole given real collection. -/
noncomputable def realHierarchy (R : ZFSet) (o : Ordinal) : ZFSet :=
  hierarchy (realSeed R) o


end TuringJump.Models.DefinableSubsets
