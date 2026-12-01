module

public import TuringJump.Models.DefinableHierarchy.Basic
public import TuringJump.Models.Ordinals.Definability

/-! Every original ordinal is retained by the actually constructed hierarchy,
from transitivity of the seed alone. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open Order OrdinalDefinability

/-- At stage o, every member of the actual von Neumann ordinal o is present. -/
theorem toZFSet_subset_hierarchy {B : ZFSet} (hB : B.IsTransitive) (o : Ordinal) :
    o.toZFSet ⊆ hierarchy B o := by
  induction o using Ordinal.limitRecOn with
  | zero => simp
  | add_one o ih =>
    intro x hx
    rw [Ordinal.toZFSet_add_one,ZFSet.mem_insert_iff] at hx
    rcases hx with rfl | hx
    · rw [hierarchy_add_one]
      exact toZFSet_mem_defSubsets_of_subset (transitive_hierarchy hB o) o ih
    · exact hierarchy_subset_of_le hB (lt_add_one o).le (ih hx)
  | limit o ho ih =>
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    rw [hierarchy_limit B ho]
    apply ZFSet.mem_iUnion.mpr
    refine ⟨⟨a+1,ho.succ_lt ha⟩,?_⟩
    rw [hierarchy_add_one]
    exact toZFSet_mem_defSubsets_of_subset (transitive_hierarchy hB a) a (ih a ha)

/-- The original ordinal itself is an actual member at the next stage. -/
theorem toZFSet_mem_hierarchy_add_one {B : ZFSet} (hB : B.IsTransitive) (o : Ordinal) :
    o.toZFSet ∈ hierarchy B (o+1) := by
  rw [hierarchy_add_one]
  exact toZFSet_mem_defSubsets_of_subset (transitive_hierarchy hB o) o
    (toZFSet_subset_hierarchy hB o)

end TuringJump.Models.DefinableSubsets
