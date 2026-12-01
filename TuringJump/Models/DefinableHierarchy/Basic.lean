module

public import TuringJump.Models.Satisfaction.DefinableSubsets

/-! The actual transfinite definability hierarchy over an arbitrary transitive seed.
This constructs its stages; no inner-model axioms or ordinal definability theorem
are assumed or asserted. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open Order
open scoped ZFSet

/-- Start with the given set, take actual definable subsets at successors, and
actual unions at nonzero limits. -/
noncomputable def hierarchy (B : ZFSet) (o : Ordinal) : ZFSet :=
  Ordinal.limitRecOn o B (fun _ C => defSubsets C)
    (fun o _ f => ⋃ a : Set.Iio o, f a.val a.property)

@[simp] theorem hierarchy_zero (B : ZFSet) : hierarchy B 0 = B := by
  simp [hierarchy]

@[simp] theorem hierarchy_add_one (B : ZFSet) (o : Ordinal) :
    hierarchy B (o + 1) = defSubsets (hierarchy B o) := by
  simp [hierarchy]

theorem hierarchy_limit (B : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    hierarchy B o = ⋃ a : Set.Iio o, hierarchy B a.val := by
  exact Ordinal.limitRecOn_limit o _ _ _ ho

theorem transitive_hierarchy {B : ZFSet} (hB : B.IsTransitive) (o : Ordinal) :
    (hierarchy B o).IsTransitive := by
  induction o using Ordinal.limitRecOn with
  | zero => simpa using hB
  | add_one o ih => simpa using transitive_defSubsets ih
  | limit o ho ih =>
    rw [hierarchy_limit B ho]
    exact ZFSet.IsTransitive.iUnion fun a => ih a.val a.property

/-- Inclusion holds along this actual hierarchy. This does not assert that
`defSubsets` is monotone for arbitrary inclusions of structures. -/
theorem hierarchy_subset_of_le {B : ZFSet} (hB : B.IsTransitive)
    {a b : Ordinal} (hab : a ≤ b) : hierarchy B a ⊆ hierarchy B b := by
  induction b using Ordinal.limitRecOn generalizing a with
  | zero =>
    have ha : a = 0 := le_antisymm hab zero_le
    subst a
    exact fun _ hx => hx
  | add_one b ih =>
    rcases hab.lt_or_eq with hlt | rfl
    · exact fun x hx => (hierarchy_add_one B b).symm ▸
        subset_defSubsets (transitive_hierarchy hB b)
          (ih (lt_add_one_iff.mp hlt) hx)
    · exact fun _ hx => hx
  | limit b hb ih =>
    rcases hab.lt_or_eq with hlt | rfl
    · rw [hierarchy_limit B hb]
      exact ZFSet.subset_iUnion (fun c : Set.Iio b => hierarchy B c.val) ⟨a,hlt⟩
    · exact fun _ hx => hx

theorem seed_subset_hierarchy {B : ZFSet} (hB : B.IsTransitive) (o : Ordinal) :
    B ⊆ hierarchy B o := by
  simpa using hierarchy_subset_of_le hB (show (0 : Ordinal) ≤ o from zero_le)


end TuringJump.Models.DefinableSubsets
