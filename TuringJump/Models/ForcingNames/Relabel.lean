module

public import TuringJump.Models.ForcingNames.CodedName

/-! # Recursive relabeling of arbitrary forcing-name codes

Pair entries are relabeled recursively; entries that are not ordered pairs are
retained verbatim. No well-formedness assumption is imposed on a code.
-/

@[expose] public section
namespace TuringJump.Models
universe u

noncomputable def relabelEntry (l : ZFSet.{u} → ZFSet.{u}) (σ : ZFSet.{u})
    (ih : ∀ ρ, codeSubname ρ σ → ZFSet.{u}) (q : σ) : ZFSet.{u} := by
  classical
  exact if h : ∃ ρ p, ZFSet.pair ρ p = q.val then
    ZFSet.pair (ih h.choose ⟨h.choose_spec.choose,
      h.choose_spec.choose_spec.symm ▸ q.property⟩) (l h.choose_spec.choose)
  else q.val

/-- Actual recursion on immediate coded children, preserving malformed entries. -/
noncomputable def relabelName (l : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  codeSubname_wf.fix fun σ ih => ZFSet.range (relabelEntry l σ ih)

private theorem relabelName_eq (l : ZFSet.{u} → ZFSet.{u}) (σ : ZFSet.{u}) :
    relabelName l σ = ZFSet.range
      (relabelEntry l σ (fun ρ _ => relabelName l ρ)) :=
  WellFounded.fix_eq _ _ _

private theorem relabelEntry_pair (l : ZFSet.{u} → ZFSet.{u}) (σ ρ p : ZFSet.{u})
    (h : ZFSet.pair ρ p ∈ σ) :
    relabelEntry l σ (fun τ _ => relabelName l τ) ⟨ZFSet.pair ρ p, h⟩ =
      ZFSet.pair (relabelName l ρ) (l p) := by
  classical
  unfold relabelEntry
  split
  · rename_i he
    obtain ⟨hr, hp⟩ := ZFSet.pair_inj.mp he.choose_spec.choose_spec
    exact congrArg₂ ZFSet.pair (congrArg (relabelName l) hr) (congrArg l hp)
  · rename_i he
    exact (he ⟨ρ, p, rfl⟩).elim

/-- Exact entry description, including the preserved non-pair entries. -/
theorem mem_relabelName (l : ZFSet.{u} → ZFSet.{u}) (σ z : ZFSet.{u}) :
    z ∈ relabelName l σ ↔
      (∃ ρ p, ZFSet.pair ρ p ∈ σ ∧ ZFSet.pair (relabelName l ρ) (l p) = z) ∨
      (z ∈ σ ∧ ¬ ∃ ρ p, ZFSet.pair ρ p = z) := by
  classical
  rw [relabelName_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    by_cases h : ∃ ρ p, ZFSet.pair ρ p = q.val
    · obtain ⟨ρ, p, he⟩ := h
      have hm : ZFSet.pair ρ p ∈ σ := he ▸ q.property
      have hq' : q = ⟨ZFSet.pair ρ p, hm⟩ := Subtype.ext he.symm
      rw [hq', relabelEntry_pair] at hq
      exact Or.inl ⟨ρ, p, hm, hq⟩
    · have he : relabelEntry l σ (fun τ _ => relabelName l τ) q = q.val := by
        simp [relabelEntry, h]
      rw [he] at hq
      exact Or.inr ⟨hq ▸ q.property, hq ▸ h⟩
  · rintro (⟨ρ, p, hm, he⟩ | ⟨hm, hj⟩)
    · exact ⟨⟨ZFSet.pair ρ p, hm⟩, (relabelEntry_pair l σ ρ p hm).trans he⟩
    · refine ⟨⟨z, hm⟩, ?_⟩
      simp [relabelEntry, hj]

/-- Pair entries have exactly the recursively transformed original witnesses. -/
theorem mem_pair_relabelName (l : ZFSet.{u} → ZFSet.{u}) (σ child label : ZFSet.{u}) :
    ZFSet.pair child label ∈ relabelName l σ ↔
      ∃ ρ p, ZFSet.pair ρ p ∈ σ ∧ relabelName l ρ = child ∧ l p = label := by
  rw [mem_relabelName]
  simp only [ZFSet.pair_inj]
  constructor
  · rintro (⟨ρ, p, hm, he⟩ | ⟨_, hj⟩)
    · exact ⟨ρ, p, hm, he⟩
    · exact (hj ⟨child, label, rfl, rfl⟩).elim
  · rintro ⟨ρ, p, hm, he⟩
    exact Or.inl ⟨ρ, p, hm, he⟩

/-- Non-pair junk is preserved exactly, even in malformed codes. -/
theorem mem_relabelName_of_not_pair (l : ZFSet.{u} → ZFSet.{u}) (σ z : ZFSet.{u})
    (hj : ¬ ∃ ρ p, ZFSet.pair ρ p = z) : z ∈ relabelName l σ ↔ z ∈ σ := by
  rw [mem_relabelName]
  constructor
  · rintro (⟨ρ, p, _, he⟩ | ⟨hm, _⟩)
    · exact (hj ⟨relabelName l ρ, l p, he⟩).elim
    · exact hm
  · exact fun hm => Or.inr ⟨hm, hj⟩


end TuringJump.Models
