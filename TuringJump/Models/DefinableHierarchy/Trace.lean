module

public import TuringJump.Models.DefinableHierarchy.Basic

/-! Actual ordinal-indexed graphs of the constructed definability hierarchy.
All ordinals and all level values are original objects; no recursive graph is
specified as an axiom or assumed to be internal to a model. -/

@[expose] public section
namespace TuringJump.Models.DefinableSubsets
open Order

/-- The actual graph on the strict ordinal domain o. -/
noncomputable def hierarchyTrace (B : ZFSet) (o : Ordinal) : ZFSet :=
  ZFSet.range fun a : Set.Iio o => ZFSet.pair a.val.toZFSet (hierarchy B a.val)

theorem mem_hierarchyTrace (B : ZFSet) (o : Ordinal) (z : ZFSet) :
    z ∈ hierarchyTrace B o ↔
      ∃ a : Ordinal, a < o ∧ ZFSet.pair a.toZFSet (hierarchy B a) = z := by
  rw [hierarchyTrace,ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
    fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩

theorem pair_mem_hierarchyTrace (B : ZFSet) (o : Ordinal) (x y : ZFSet) :
    ZFSet.pair x y ∈ hierarchyTrace B o ↔
      ∃ a : Ordinal, a < o ∧ a.toZFSet = x ∧ hierarchy B a = y := by
  rw [mem_hierarchyTrace]
  simp only [ZFSet.pair_inj]

@[simp] theorem ordinal_pair_mem_hierarchyTrace (B : ZFSet) (o a : Ordinal) (y : ZFSet) :
    ZFSet.pair a.toZFSet y ∈ hierarchyTrace B o ↔ a < o ∧ y = hierarchy B a := by
  rw [pair_mem_hierarchyTrace]
  constructor
  · rintro ⟨b,hb,he,hy⟩
    have hba : b = a := Ordinal.toZFSet_injective he
    exact ⟨hba ▸ hb,by simpa only [hba] using hy.symm⟩
  · rintro ⟨ha,rfl⟩
    exact ⟨a,ha,rfl,rfl⟩


@[simp] theorem hierarchyTrace_zero (B : ZFSet) : hierarchyTrace B 0 = ∅ := by
  ext z
  simp [mem_hierarchyTrace]


@[simp] theorem hierarchyTrace_add_one (B : ZFSet) (o : Ordinal) :
    hierarchyTrace B (o+1) = insert (ZFSet.pair o.toZFSet (hierarchy B o)) (hierarchyTrace B o) := by
  ext z
  rw [mem_hierarchyTrace,ZFSet.mem_insert_iff,mem_hierarchyTrace]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases (lt_add_one_iff.mp ha).lt_or_eq with ha | rfl
    · exact Or.inr ⟨a,ha,rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨a,ha,rfl⟩)
    · exact ⟨o,lt_add_one o,rfl⟩
    · exact ⟨a,ha.trans (lt_add_one o),rfl⟩

theorem hierarchyTrace_limit (B : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    hierarchyTrace B o = ZFSet.iUnion (fun a : Set.Iio o => hierarchyTrace B a.val) := by
  ext z
  rw [mem_hierarchyTrace,ZFSet.mem_iUnion]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a+1,ho.succ_lt ha⟩,(mem_hierarchyTrace B (a+1) _).mpr ⟨a,lt_add_one a,rfl⟩⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha,rfl⟩ := (mem_hierarchyTrace B b.val z).mp hb
    exact ⟨a,ha.trans b.property,rfl⟩

/-- All previous actual levels, as a set. -/
noncomputable def hierarchyStageRange (B : ZFSet) (o : Ordinal) : ZFSet :=
  ZFSet.range fun a : Set.Iio o => hierarchy B a.val

theorem mem_hierarchyStageRange (B : ZFSet) (o : Ordinal) (x : ZFSet) :
    x ∈ hierarchyStageRange B o ↔ ∃ a < o, hierarchy B a = x := by
  rw [hierarchyStageRange,ZFSet.mem_range]
  exact ⟨fun ⟨a,ha⟩ => ⟨a.val,a.property,ha⟩,
    fun ⟨a,ha,he⟩ => ⟨⟨a,ha⟩,he⟩⟩

theorem hierarchy_limit_eq_sUnion_range (B : ZFSet) {o : Ordinal} (ho : IsSuccLimit o) :
    hierarchy B o = ZFSet.sUnion (hierarchyStageRange B o) := by
  rw [hierarchy_limit B ho]
  rfl

end TuringJump.Models.DefinableSubsets
