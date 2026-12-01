module

public import TuringJump.Degrees.CountableLowerCone
public import TuringJump.Degrees.Jump
public import Mathlib.Order.Ideal

/-! The actual countable ideal of degrees arithmetic in one original degree.
Its membership is finite-jump reducibility, not assumed arithmetic truth. -/

@[expose] public section
namespace TuringJump.ClassicalDegree

/-- Successive actual jumps form an increasing sequence. -/
theorem monotone_iterate_jump (a : ClassicalDegree) : Monotone (fun n : ℕ => (jump^[n]) a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact le_jump _

/-- All degrees below some finite jump of the original degree. -/
def arithmeticJumpIdeal (a : ClassicalDegree) : Order.Ideal ClassicalDegree where
  carrier := {x | ∃ n : ℕ, x ≤ (jump^[n]) a}
  lower' := by
    intro x y hyx
    rintro ⟨n,hn⟩
    exact ⟨n,hyx.trans hn⟩
  nonempty' := ⟨a,0,le_rfl⟩
  directed' := by
    rintro x ⟨n,hn⟩ y ⟨m,hm⟩
    refine ⟨(jump^[max n m]) a,⟨max n m,le_rfl⟩,?_,?_⟩
    · exact hn.trans (monotone_iterate_jump a (Nat.le_max_left n m))
    · exact hm.trans (monotone_iterate_jump a (Nat.le_max_right n m))


theorem self_mem_arithmeticJumpIdeal (a : ClassicalDegree) : a ∈ arithmeticJumpIdeal a :=
  ⟨0,le_rfl⟩

theorem jump_mem_arithmeticJumpIdeal {a x : ClassicalDegree}
    (hx : x ∈ arithmeticJumpIdeal a) : jump x ∈ arithmeticJumpIdeal a := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n+1,?_⟩
  rw [Function.iterate_succ_apply']
  exact jump_mono hn

theorem countable_arithmeticJumpIdeal (a : ClassicalDegree) :
    (arithmeticJumpIdeal a : Set ClassicalDegree).Countable := by
  have he : (arithmeticJumpIdeal a : Set ClassicalDegree) = ⋃ n : ℕ, Set.Iic ((jump^[n]) a) := by
    ext x
    change (∃ n : ℕ, x ≤ (jump^[n]) a) ↔ x ∈ ⋃ n : ℕ, Set.Iic ((jump^[n]) a)
    simp only [Set.mem_iUnion,Set.mem_Iic]
  rw [he]
  exact Set.countable_iUnion (fun n => countable_Iic _)

/-- Finitely many original arithmetic degrees admit one finite-jump bound. The empty parameter
type is included, using bound zero. -/
theorem exists_common_arithmeticJump_bound {α : Type*} [Fintype α]
    (a : ClassicalDegree) (p : α → arithmeticJumpIdeal a) :
    ∃ n : ℕ, ∀ i : α, (p i).val ≤ (jump^[n]) a := by
  classical
  choose n hn using fun i => (p i).property
  refine ⟨Finset.univ.sup n,fun i => ?_⟩
  exact (hn i).trans (monotone_iterate_jump a (Finset.le_sup (Finset.mem_univ i)))

end TuringJump.ClassicalDegree
