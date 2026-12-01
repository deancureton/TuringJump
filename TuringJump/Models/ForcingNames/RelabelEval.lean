module

public import TuringJump.Models.ForcingNames.Relabel

/-! Entries of checked names: every entry consists of a checked member
and the fixed top condition. -/

@[expose] public section
namespace TuringJump.Models
universe u


private theorem mem_codedCheck_entry (top x z : ZFSet.{u}) :
    z ∈ codedCheck top x ↔ ∃ y ∈ x, ZFSet.pair (codedCheck top y) top = z := by
  have he : codedCheck top x = ZFSet.range
      (fun y : x => ZFSet.pair (codedCheck top y.val) top) :=
    WellFounded.fix_eq _ _ _
  rw [he, ZFSet.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.property, hy⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, hy⟩, he⟩

/-- Relabeling a checked name changes its label and retains the original set. -/
@[simp] theorem relabelName_codedCheck (l : ZFSet.{u} → ZFSet.{u})
    (top x : ZFSet.{u}) :
    relabelName l (codedCheck top x) = codedCheck (l top) x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [mem_relabelName, mem_codedCheck_entry (l top) x z]
    constructor
    · rintro (⟨ρ, p, hp, he⟩ | ⟨hm, hj⟩)
      · obtain ⟨y, hy, hρ, htop⟩ := (pair_mem_codedCheck top x ρ p).mp hp
        refine ⟨y, hy, ?_⟩
        rw [← hρ, htop, ih y hy] at he
        exact he
      · obtain ⟨y, _, he⟩ := (mem_codedCheck_entry top x z).mp hm
        exact (hj ⟨codedCheck top y, top, he⟩).elim
    · rintro ⟨y, hy, he⟩
      refine Or.inl ⟨codedCheck top y, top,
        (pair_mem_codedCheck top x _ _).mpr ⟨y, hy, rfl, rfl⟩, ?_⟩
      rw [ih y hy]
      exact he

end TuringJump.Models
