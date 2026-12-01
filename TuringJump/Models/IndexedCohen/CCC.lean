module

public import TuringJump.Models.FiniteDeltaSystem
public import TuringJump.Models.IndexedCohen.Conditions

/-! The actual forcing countable chain condition for arbitrary indexed Cohen conditions. -/
public section
namespace TuringJump.Models.IndexedCohen

open Condition

private theorem countable_support_fiber {ι : Type*} (s : Finset ι) :
    {p : Condition ι | p.support = s}.Countable := by
  classical
  let t := s ×ˢ (Finset.univ : Finset Bool)
  apply Set.MapsTo.countable_of_injOn (f := Condition.graph)
    (t := (t.powerset : Set (Finset (ι × Bool))))
  · intro p hp
    apply Finset.mem_powerset.mpr
    intro x hx
    apply Finset.mem_product.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rw [← hp]
    exact mem_support.mpr ⟨x.2, hx⟩
  · intro p _ q _ h
    exact Condition.ext h
  · exact t.powerset.countable_toSet

/-- Every pairwise incompatible family of finite binary conditions is countable.
Incompatibility means absence of a common stronger condition. -/
theorem countable_of_pairwise_incompatible {ι : Type*} {A : Set (Condition ι)}
    (hA : A.Pairwise (fun p q => ¬ ∃ r, r ≤ p ∧ r ≤ q)) : A.Countable := by
  classical
  by_contra hAc
  have hS : ¬ (Condition.support '' A).Countable := by
    intro hc
    apply hAc
    exact countable_of_countable_image_fibers Condition.support hc
      (fun s => (countable_support_fiber s).mono (fun _ h => h.2))
  obtain ⟨T, hTS, hTc, r, hr⟩ := exists_uncountable_deltaSystem hS
  let pick : T → Condition ι := fun s => Classical.choose (hTS s.property)
  have hpick (s : T) : pick s ∈ A ∧ (pick s).support = s.val :=
    Classical.choose_spec (hTS s.property)
  let color : T → (r → Option Bool) := fun s i =>
    if h : ∃ b, (pick s).Mem i.val b then some (Classical.choose h) else none
  have hTuniv : ¬ (Set.univ : Set T).Countable := by
    intro hc
    apply hTc
    simpa using hc.image (fun s : T => s.val)
  obtain ⟨c, hc⟩ := exists_uncountable_fiber_on hTuniv color
  simp only [Set.mem_univ, true_and] at hc
  have hex : ∃ s ∈ {s : T | color s = c}, ∃ t ∈ {s : T | color s = c}, s ≠ t := by
    by_contra h
    push Not at h
    apply hc
    by_cases hn : ({s : T | color s = c}).Nonempty
    · obtain ⟨s, hs⟩ := hn
      exact (Set.countable_singleton s).mono (fun t ht => by
        have := h s hs t ht
        simpa using this.symm)
    · exact (Set.not_nonempty_iff_eq_empty.mp hn) ▸ Set.countable_empty
  obtain ⟨s, hs, t, ht, hst⟩ := hex
  apply hA (hpick s).1 (hpick t).1
  · intro he
    apply hst
    apply Subtype.ext
    exact (hpick s).2.symm.trans ((congrArg Condition.support he).trans (hpick t).2)
  · apply compatible_iff_agree.mpr
    intro i a b ha hb
    have hi : i ∈ r := by
      rw [← hr s.property t.property (fun he => hst (Subtype.ext he))]
      exact Finset.mem_inter.mpr ⟨(hpick s).2 ▸ mem_support.mpr ⟨a, ha⟩,
        (hpick t).2 ▸ mem_support.mpr ⟨b, hb⟩⟩
    have he : color s ⟨i, hi⟩ = color t ⟨i, hi⟩ :=
      congrFun (hs.trans ht.symm) ⟨i, hi⟩
    have hsa : color s ⟨i, hi⟩ = some a := by
      dsimp [color]
      rw [dite_eq_left ⟨a, ha⟩]
      congr 1
      exact (pick s).functional i _ a (Classical.choose_spec (show ∃ b, (pick s).Mem i b from ⟨a, ha⟩)) ha
    have htb : color t ⟨i, hi⟩ = some b := by
      dsimp [color]
      rw [dite_eq_left ⟨b, hb⟩]
      congr 1
      exact (pick t).functional i _ b (Classical.choose_spec (show ∃ a, (pick t).Mem i a from ⟨b, hb⟩)) hb
    exact Option.some.inj (hsa.symm.trans (he.trans htb))

end TuringJump.Models.IndexedCohen
