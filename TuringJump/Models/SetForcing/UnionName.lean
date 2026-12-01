module

public import TuringJump.Models.SetForcing.Atomic

/-! Actual union names on the arbitrary original set-coded forcing. Ground-model
membership and forcing preservation are separate obligations. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open TuringJump.Models

variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Small subtype of parsed entries whose labels are original conditions. -/
abbrev CodedUnionEntry (σ : ZFSet) := CodedActiveEntry {p | p ∈ P} σ

omit [Preorder (CodedCondition P)] in
private theorem child_eq {σ τ p : ZFSet} (h : ZFSet.pair τ p ∈ σ)
    (hp : p ∈ P) :
    codedEntryChild (⟨⟨ZFSet.pair τ p, h⟩, τ, p, hp, rfl⟩ : CodedUnionEntry (P := P) σ) = τ := by
  let a : CodedUnionEntry (P := P) σ := ⟨⟨ZFSet.pair τ p, h⟩, τ, p, hp, rfl⟩
  obtain ⟨q, _, he⟩ := a.property.choose_spec
  exact (ZFSet.pair_inj.mp he).1

/-- Small nested index of two parsed entries and a common stronger condition. -/
abbrev CodedUnionIndex (σ : ZFSet) :=
  (a : CodedUnionEntry (P := P) σ) × (b : CodedUnionEntry (P := P) (codedEntryChild a)) ×
    {s : P // ∃ p q : CodedCondition P,
      ZFSet.pair (codedEntryChild a) p.val = a.val.val ∧
      ZFSet.pair (codedEntryChild b) q.val = b.val.val ∧
      (⟨s.val, s.property⟩ : CodedCondition P) ≤ p ∧
      (⟨s.val, s.property⟩ : CodedCondition P) ≤ q}

/-- A filter-independent union name, indexed only by small original sets. -/
noncomputable def codedUnionName (σ : ZFSet) : ZFSet :=
  ZFSet.range fun i : CodedUnionIndex (P := P) σ => ZFSet.pair (codedEntryChild i.2.1) i.2.2.val.val

/-- Exactly the guarded two-step entries with a common stronger condition. -/
theorem pair_mem_codedUnionName (σ ρ s : ZFSet) :
    ZFSet.pair ρ s ∈ codedUnionName (P := P) σ ↔
      ∃ τ, ∃ p q r : CodedCondition P,
        ZFSet.pair τ p.val ∈ σ ∧ ZFSet.pair ρ q.val ∈ τ ∧
        r.val = s ∧ r ≤ p ∧ r ≤ q := by
  rw [codedUnionName, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a, b, r, hr⟩, he⟩
    obtain ⟨p, q, hp, hq, hrp, hrq⟩ := hr
    obtain ⟨hρ, hs⟩ := ZFSet.pair_inj.mp he
    have hm : ZFSet.pair (codedEntryChild b) q.val ∈ codedEntryChild a :=
      hq ▸ b.val.property
    rw [hρ] at hm
    exact ⟨codedEntryChild a, p, q, ⟨r.val, r.property⟩,
      hp ▸ a.val.property, hm, hs, hrp, hrq⟩
  · rintro ⟨τ, p, q, r, hp, hq, rfl, hrp, hrq⟩
    let a : CodedUnionEntry (P := P) σ := ⟨⟨ZFSet.pair τ p.val, hp⟩, τ, p.val, p.mem, rfl⟩
    have ha : codedEntryChild a = τ := child_eq hp p.mem
    let b : CodedUnionEntry (P := P) (codedEntryChild a) :=
      ⟨⟨ZFSet.pair ρ q.val, ha.symm ▸ hq⟩, ρ, q.val, q.mem, rfl⟩
    have hb : codedEntryChild b = ρ := child_eq (ha.symm ▸ hq) q.mem
    refine ⟨⟨a, b, ⟨⟨r.val, r.mem⟩, p, q, ?_, ?_, hrp, hrq⟩⟩, ?_⟩
    · exact congrArg (fun t => ZFSet.pair t p.val) ha
    · exact congrArg (fun t => ZFSet.pair t q.val) hb
    · exact congrArg (fun t => ZFSet.pair t r.val) hb

/-- Exact union valuation for every filter; no genericity is required. -/
theorem codedNameEval_codedUnionName
    (F : Order.PFilter (CodedCondition P)) (σ : ZFSet) :
    codedNameEval {p | p ∈ genericFilterSet P F} (codedUnionName (P := P) σ) =
      ZFSet.sUnion (codedNameEval {p | p ∈ genericFilterSet P F} σ) := by
  let G : Set ZFSet := {p | p ∈ genericFilterSet P F}
  have filter_mem (p : CodedCondition P) : p.val ∈ G ↔ p ∈ F := by
    change p.val ∈ genericFilterSet P F ↔ p ∈ F
    rw [mem_genericFilterSet]
    constructor
    · rintro ⟨q, hq, he⟩
      exact (CodedCondition.ext he) ▸ hq
    · exact fun hp => ⟨p, hp, rfl⟩
  apply ZFSet.ext
  intro x
  change x ∈ codedNameEval G (codedUnionName (P := P) σ) ↔ x ∈ ZFSet.sUnion (codedNameEval G σ)
  rw [mem_codedNameEval, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨ρ, s, hs, hsG, hx⟩
    obtain ⟨τ, p, q, r, hp, hq, hrs, hrp, hrq⟩ :=
      (pair_mem_codedUnionName (P := P) σ ρ s).mp hs
    have hrF : r ∈ F := (filter_mem r).mp (hrs.symm ▸ hsG)
    have hpF : p ∈ F := Order.PFilter.mem_of_le hrp hrF
    have hqF : q ∈ F := Order.PFilter.mem_of_le hrq hrF
    exact ⟨codedNameEval G τ,
      (mem_codedNameEval G σ _).mpr ⟨τ, p.val, hp, (filter_mem p).mpr hpF, rfl⟩,
      (mem_codedNameEval G τ x).mpr ⟨ρ, q.val, hq, (filter_mem q).mpr hqF, hx⟩⟩
  · rintro ⟨y, hy, hx⟩
    obtain ⟨τ, p, hp, hpG, rfl⟩ := (mem_codedNameEval G σ y).mp hy
    obtain ⟨ρ, q, hq, hqG, hρ⟩ := (mem_codedNameEval G τ x).mp hx
    obtain ⟨p', hpF, hp'⟩ := (mem_genericFilterSet P F p).mp hpG
    obtain ⟨q', hqF, hq'⟩ := (mem_genericFilterSet P F q).mp hqG
    obtain ⟨r, hrF, hrp, hrq⟩ := F.directed p' hpF q' hqF
    refine ⟨ρ, r.val, (pair_mem_codedUnionName (P := P) σ ρ r.val).mpr ?_,
      (filter_mem r).mpr hrF, hρ⟩
    exact ⟨τ, p', q', r, hp'.symm ▸ hp, hq'.symm ▸ hq, rfl, hrp, hrq⟩

end TuringJump.Models.SetForcing
