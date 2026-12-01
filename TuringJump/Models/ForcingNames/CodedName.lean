module

public import Mathlib.SetTheory.ZFC.Rank

/-! # Ground-set coded forcing names

Every code and its valuation stays in the original ZFSet universe. Internal
membership in a ground model and the forcing theorem remain separate obligations.
-/

@[expose] public section
namespace TuringJump.Models
universe u

/-- The immediate child relation on arbitrary ground-set codes. -/
def codeSubname (σ τ : ZFSet.{u}) : Prop := ∃ p, ZFSet.pair σ p ∈ τ

theorem codeSubname_rank_lt {σ τ : ZFSet.{u}} (h : codeSubname σ τ) :
    ZFSet.rank σ < ZFSet.rank τ := by
  obtain ⟨p, hp⟩ := h
  have h₁ : σ ∈ ({σ} : ZFSet) := by simp
  have h₂ : ({σ} : ZFSet) ∈ ZFSet.pair σ p := by simp [ZFSet.pair]
  exact (ZFSet.rank_lt_of_mem h₁).trans
    ((ZFSet.rank_lt_of_mem h₂).trans (ZFSet.rank_lt_of_mem hp))

theorem codeSubname_wf : WellFounded (codeSubname.{u}) :=
  (InvImage.wf ZFSet.rank Ordinal.lt_wf).mono fun _ _ h => codeSubname_rank_lt h

/-- Small subtype of the entries carrying a label in `G`. -/
abbrev CodedActiveEntry (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :=
  {q : τ // ∃ σ p, p ∈ G ∧ ZFSet.pair σ p = q.val}

/-- Choose a child from an actual active pair entry. -/
noncomputable def codedEntryChild {G : Set ZFSet.{u}} {τ : ZFSet.{u}}
    (q : CodedActiveEntry G τ) : ZFSet.{u} := q.property.choose

theorem codedEntryChild_subname {G : Set ZFSet.{u}} {τ : ZFSet.{u}}
    (q : CodedActiveEntry G τ) : codeSubname (codedEntryChild q) τ := by
  obtain ⟨p, _, hp⟩ := q.property.choose_spec
  exact ⟨p, hp ▸ q.val.property⟩

/-- Actual valuation by recursion on the coded child relation. -/
noncomputable def codedNameEval (G : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  codeSubname_wf.fix fun τ ih =>
    ZFSet.range fun q : CodedActiveEntry G τ => ih (codedEntryChild q) (codedEntryChild_subname q)

private theorem codedNameEval_eq (G : Set ZFSet.{u}) (τ : ZFSet.{u}) :
    codedNameEval G τ = ZFSet.range
      (fun q : CodedActiveEntry G τ => codedNameEval G (codedEntryChild q)) :=
  WellFounded.fix_eq _ _ _

/-- Exact membership in the valuation, with no assumed evaluation function. -/
theorem mem_codedNameEval (G : Set ZFSet.{u}) (τ x : ZFSet.{u}) :
    x ∈ codedNameEval G τ ↔
      ∃ σ p, ZFSet.pair σ p ∈ τ ∧ p ∈ G ∧ codedNameEval G σ = x := by
  rw [codedNameEval_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp, he⟩ := q.property.choose_spec
    exact ⟨codedEntryChild q, p, he ▸ q.val.property, hp, hq⟩
  · rintro ⟨σ, p, hm, hp, hx⟩
    let q : CodedActiveEntry G τ := ⟨⟨ZFSet.pair σ p, hm⟩, σ, p, hp, rfl⟩
    refine ⟨q, ?_⟩
    obtain ⟨p', _, he⟩ := q.property.choose_spec
    have hc : codedEntryChild q = σ := (ZFSet.pair_inj.mp he).1
    simpa [hc] using hx

/-- A checked code for every original ground set. -/
noncomputable def codedCheck (top : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  ZFSet.mem_wf.fix fun x ih =>
    ZFSet.range fun y : x => ZFSet.pair (ih y.val y.property) top

private theorem codedCheck_eq (top x : ZFSet.{u}) :
    codedCheck top x = ZFSet.range
      (fun y : x => ZFSet.pair (codedCheck top y.val) top) :=
  WellFounded.fix_eq _ _ _

/-- Checked codes contain exactly the checked members, labelled by top. -/
theorem pair_mem_codedCheck (top x σ p : ZFSet.{u}) :
    ZFSet.pair σ p ∈ codedCheck top x ↔
      ∃ y ∈ x, codedCheck top y = σ ∧ p = top := by
  rw [codedCheck_eq, ZFSet.mem_range]
  simp only [ZFSet.pair_inj]
  constructor
  · rintro ⟨y, hy, hp⟩
    exact ⟨y.val, y.property, hy, hp.symm⟩
  · rintro ⟨y, hy, he, hp⟩
    exact ⟨⟨y, hy⟩, he, hp.symm⟩

/-- Evaluation recovers every ground set whenever top belongs to the filter. -/
@[simp] theorem codedNameEval_codedCheck (G : Set ZFSet.{u}) (top : ZFSet.{u})
    (htop : top ∈ G) (x : ZFSet.{u}) : codedNameEval G (codedCheck top x) = x := by
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    apply ZFSet.ext
    intro z
    rw [mem_codedNameEval]
    constructor
    · rintro ⟨σ, p, hm, _, he⟩
      obtain ⟨y, hy, hs, _⟩ := (pair_mem_codedCheck top x σ p).mp hm
      rw [← hs, ih y hy] at he
      exact he ▸ hy
    · intro hz
      exact ⟨codedCheck top z, top,
        (pair_mem_codedCheck top x _ _).mpr ⟨z, hz, rfl, rfl⟩,
        htop, ih z hz⟩

end TuringJump.Models
