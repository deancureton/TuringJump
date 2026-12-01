module

public import TuringJump.Models.DefinableHierarchy.Trace

/-! Local recursive characterization of the actual hierarchy graph. The limit
clause refers only to graph entries at smaller ordinals. This is a semantic
preparation for a finite formula, not an assumed internal recursion principle. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open Order

/-- Exact domain, no junk, and the three local recursion clauses. -/
def TraceSpecification (B : ZFSet) (o : Ordinal) (H : ZFSet) : Prop :=
  (∀ z ∈ H, ∃ a < o, ∃ y, z = ZFSet.pair a.toZFSet y) ∧
  (∀ a < o, ∃! y, ZFSet.pair a.toZFSet y ∈ H) ∧
  (∀ y, ZFSet.pair (0 : Ordinal).toZFSet y ∈ H → y = B) ∧
  (∀ a, a+1 < o → ∀ x y, ZFSet.pair a.toZFSet x ∈ H →
    ZFSet.pair (a+1).toZFSet y ∈ H → y = defSubsets x) ∧
  (∀ a, IsSuccLimit a → a < o → ∀ y, ZFSet.pair a.toZFSet y ∈ H →
    ∀ z, z ∈ y ↔ ∃ b < a, ∃ v, ZFSet.pair b.toZFSet v ∈ H ∧ z ∈ v)

theorem hierarchyTrace_specification (B : ZFSet) (o : Ordinal) :
    TraceSpecification B o (hierarchyTrace B o) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (mem_hierarchyTrace B o z).mp hz
    exact ⟨a,ha,hierarchy B a,rfl⟩
  · intro a ha
    exact ⟨hierarchy B a,(ordinal_pair_mem_hierarchyTrace B o a _).mpr ⟨ha,rfl⟩,
      fun y hy => ((ordinal_pair_mem_hierarchyTrace B o a y).mp hy).2⟩
  · intro y hy
    simpa using ((ordinal_pair_mem_hierarchyTrace B o 0 y).mp hy).2
  · intro a _ x y hx hy
    have hx := ((ordinal_pair_mem_hierarchyTrace B o a x).mp hx).2
    have hy := ((ordinal_pair_mem_hierarchyTrace B o (a+1) y).mp hy).2
    simpa only [hx,hierarchy_add_one] using hy
  · intro a ha hao y hy z
    have hy := ((ordinal_pair_mem_hierarchyTrace B o a y).mp hy).2
    rw [hy,hierarchy_limit B ha,ZFSet.mem_iUnion]
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b.val,b.property,hierarchy B b.val,
        (ordinal_pair_mem_hierarchyTrace B o b.val _).mpr ⟨b.property.trans hao,rfl⟩,hb⟩
    · rintro ⟨b,hb,v,hv,hz⟩
      have hv := ((ordinal_pair_mem_hierarchyTrace B o b v).mp hv).2
      exact ⟨⟨b,hb⟩,hv ▸ hz⟩

/-- The local clauses force every value to be the actual recursively constructed
level. No transitivity, countability, or internal model assumption is used. -/
theorem TraceSpecification.value_eq {B H : ZFSet} {o : Ordinal}
    (h : TraceSpecification B o H) {a : Ordinal} (ha : a < o) {y : ZFSet}
    (hy : ZFSet.pair a.toZFSet y ∈ H) : y = hierarchy B a := by
  induction a using Ordinal.limitRecOn generalizing y with
  | zero => simpa using h.2.2.1 y hy
  | add_one a ih =>
    obtain ⟨x,hx,_⟩ := h.2.1 a ((lt_add_one a).trans ha)
    have he := ih ((lt_add_one a).trans ha) hx
    simpa only [he,hierarchy_add_one] using h.2.2.2.1 a ha x y hx hy
  | limit a hlim ih =>
    apply ZFSet.ext
    intro z
    rw [h.2.2.2.2 a hlim ha y hy z,hierarchy_limit B hlim,ZFSet.mem_iUnion]
    constructor
    · rintro ⟨b,hb,v,hv,hz⟩
      exact ⟨⟨b,hb⟩,(ih b hb (hb.trans ha) hv) ▸ hz⟩
    · rintro ⟨b,hz⟩
      obtain ⟨v,hv,_⟩ := h.2.1 b.val (b.property.trans ha)
      exact ⟨b.val,b.property,v,hv,(ih b.val b.property (b.property.trans ha) hv).symm ▸ hz⟩

theorem traceSpecification_iff (B : ZFSet) (o : Ordinal) (H : ZFSet) :
    TraceSpecification B o H ↔ H = hierarchyTrace B o := by
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨a,ha,y,rfl⟩ := h.1 z hz
      exact (ordinal_pair_mem_hierarchyTrace B o a y).mpr ⟨ha,h.value_eq ha hz⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := (mem_hierarchyTrace B o z).mp hz
      obtain ⟨y,hy,_⟩ := h.2.1 a ha
      exact h.value_eq ha hy ▸ hy
  · rintro rfl
    exact hierarchyTrace_specification B o

end TuringJump.Models.DefinableSubsets
