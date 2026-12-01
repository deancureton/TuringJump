module

public import TuringJump.Models.Collapse.NameEntries
public import TuringJump.Models.Collapse.NumeralPreservation
public import TuringJump.Models.ForcingNames.Relabel

/-! The collapse of an elementary membership hull preserves and reflects
the property of being an ordered pair. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen
open FirstOrder

/-- Pair classification is reflected even for arbitrary original hull objects. -/
theorem collapseElement_isPair_iff
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S) (z : S) :
    (∃ a b, ZFSet.pair a b = collapseElement e z) ↔
      ∃ a b, ZFSet.pair a b = z.val.value := by
  constructor
  · rintro ⟨a,b,hab⟩
    let t : S := ⟨⟨{z.val.value,z.val.value}⟩,elementary_unorderedPair_mem S z z⟩
    have hz : collapseElement e z ∈ collapseElement e t :=
      (collapseElement_mem_iff e z t).mpr (by simp [t])
    rw [← hab] at hz
    obtain ⟨A,B,_,_,hAB⟩ := pair_mem_collapseElement_lift e t hz
    have he : ZFSet.pair A.val.value B.val.value = z.val.value := by
      simpa only [t,ZFSet.mem_pair,or_self] using hAB
    exact ⟨_,_,he⟩
  · rintro ⟨a,b,hab⟩
    have h := elementary_pair_components_mem S a b ((SetUniverse.ext hab).symm ▸ z.property)
    let A : S := ⟨⟨a⟩,h.1⟩
    let B : S := ⟨⟨b⟩,h.2⟩
    exact ⟨collapseElement e A,collapseElement e B,
      (collapseElement_pair e A B z hab.symm).symm⟩


end TuringJump.Models.CodedCohen
