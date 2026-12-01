module

public import TuringJump.Models.Satisfaction.AssignmentSets
public import TuringJump.Models.Satisfaction.Recursion

/-! Internal finite assignments for the external satisfaction relation.
Assignment codes are identified with their finite graph representations. -/
@[expose] public section
namespace TuringJump.Models.SetSatisfaction


/-- The original external assignment code is exactly the finite inserted graph. -/
theorem assignmentCode_eq_graph (B : ZFSet) {n : ℕ} (v : Fin n → B) :
    assignmentCode B v = FiniteAssignmentInternal.graph (fun i => (v i).val) := by
  ext z
  simp only [assignmentCode, CodedCollapse.mem_sequenceCode,
    FiniteAssignmentInternal.mem_graph]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.val, by simpa using i.isLt⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.val, by simp⟩, by simp⟩

/-- A total unique graph on the actual finite ordinal is an original assignment
code, including the zero-domain case. -/
theorem eq_assignmentCode_of_graph {B g : ZFSet} {n : ℕ}
    (hg : g ⊆ ZFSet.prod (finiteOrdinal n).value B ∧
      ∀ x ∈ (finiteOrdinal n).value, ∃ y ∈ B, ZFSet.pair x y ∈ g ∧
        ∀ z ∈ B, ZFSet.pair x z ∈ g → z = y) :
    ∃ v : Fin n → B, g = assignmentCode B v := by
  classical
  have H (i : Fin n) := hg.2 (finiteOrdinal i.val).value
    ((FiniteAssignmentInternal.mem_finiteOrdinal_iff n _).mpr ⟨i.val, i.isLt, rfl⟩)
  choose v hv hedge huniq using H
  refine ⟨fun i => ⟨v i, hv i⟩, ?_⟩
  rw [assignmentCode_eq_graph]
  ext z
  rw [FiniteAssignmentInternal.mem_graph]
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, he⟩ := ZFSet.mem_prod.mp (hg.1 hz)
    obtain ⟨k, hk, rfl⟩ := (FiniteAssignmentInternal.mem_finiteOrdinal_iff n x).mp hx
    let i : Fin n := ⟨k, hk⟩
    have he' : ZFSet.pair (finiteOrdinal i.val).value y ∈ g := he ▸ hz
    have hyv := huniq i y hy he'
    exact ⟨i, he.trans (congrArg (ZFSet.pair _) hyv)⟩
  · rintro ⟨i, rfl⟩
    exact hedge i


end TuringJump.Models.SetSatisfaction
