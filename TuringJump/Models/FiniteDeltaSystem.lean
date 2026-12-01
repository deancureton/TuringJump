module

public import Mathlib.Tactic

/-! Uncountable delta systems of finite sets, without restrictions on the ambient type. -/
public section
namespace TuringJump.Models

private theorem maximal_disjoint_family {α : Type*} (S : Set (Finset α)) :
    ∃ T : Set (Finset α), Maximal
      (fun T => T ⊆ S ∧ T.Pairwise (fun x y => Disjoint x y)) T := by
  classical
  apply zorn_subset {T | T ⊆ S ∧ T.Pairwise (fun x y => Disjoint x y)}
  intro c hc hchain
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := hx
    exact (hc ht).1 hxt
  · intro x hx y hy hne
    obtain ⟨t, ht, hxt⟩ := hx
    obtain ⟨u, hu, hyu⟩ := hy
    rcases hchain.total ht hu with h | h
    · exact (hc hu).2 (h hxt) hyu hne
    · exact (hc ht).2 hxt (h hyu) hne
  · intro t ht x hx
    exact Set.mem_sUnion_of_mem hx ht

/-- If every point belongs to only countably many members, an uncountable
family of finite sets has an uncountable pairwise disjoint subfamily. -/
theorem exists_uncountable_disjoint {α : Type*} {S : Set (Finset α)}
    (hS : ¬ S.Countable)
    (hf : ∀ a : α, {x ∈ S | a ∈ x}.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ T.Pairwise (fun x y => Disjoint x y) := by
  classical
  obtain ⟨T, hT, hmax⟩ := maximal_disjoint_family S
  refine ⟨T, hT.1, ?_, hT.2⟩
  intro hTc
  have hU : (⋃ x ∈ T, (x : Set α)).Countable :=
    hTc.biUnion (fun x _ => x.countable_toSet)
  have hcover : S ⊆ T ∪ ⋃ a ∈ (⋃ x ∈ T, (x : Set α)), {x ∈ S | a ∈ x} := by
    intro x hx
    by_cases hxt : x ∈ T
    · exact Or.inl hxt
    · right
      by_contra h
      have hd : ∀ y ∈ T, Disjoint x y := by
        intro y hy
        apply Finset.disjoint_left.mpr
        intro a hax hay
        apply h
        exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
          ⟨Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hay⟩⟩, hx, hax⟩⟩
      have hins : (insert x T).Pairwise (fun x y => Disjoint x y) := by
        intro y hy z hz hne
        rcases hy with rfl | hy <;> rcases hz with rfl | hz
        · exact (hne rfl).elim
        · exact hd z hz
        · exact (hd y hy).symm
        · exact hT.2 hy hz hne
      have he := hmax ⟨Set.insert_subset hx hT.1, hins⟩ (Set.subset_insert x T)
      exact hxt (he (Set.mem_insert x T))
  exact hS ((hTc.union (hU.biUnion (fun a _ => hf a))).mono hcover)

/-- Bounded-size form of the uncountable delta-system lemma. -/
theorem exists_uncountable_deltaSystem_of_card_le {α : Type*} [DecidableEq α]
    (n : ℕ) {S : Set (Finset α)} (hS : ¬ S.Countable)
    (hn : ∀ x ∈ S, x.card ≤ n) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ r : Finset α,
      T.Pairwise (fun x y => x ∩ y = r) := by
  classical
  induction n generalizing S with
  | zero =>
      exact (hS ((Set.countable_singleton ∅).mono (by
        intro x hx
        simpa using Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hn x hx))))).elim
  | succ n ih =>
      by_cases hf : ∀ a : α, {x ∈ S | a ∈ x}.Countable
      · obtain ⟨T, hTS, hT, hd⟩ := exists_uncountable_disjoint hS hf
        exact ⟨T, hTS, hT, ∅, fun x hx y hy hne =>
          Finset.disjoint_iff_inter_eq_empty.mp (hd hx hy hne)⟩
      · push Not at hf
        obtain ⟨a, ha⟩ := hf
        let A : Set (Finset α) := {x ∈ S | a ∈ x}
        have hinj : Set.InjOn (fun x : Finset α => x.erase a) A := by
          intro x hx y hy he
          change x.erase a = y.erase a at he
          have hx' := Finset.insert_erase hx.2
          have hy' := Finset.insert_erase hy.2
          rw [he] at hx'
          exact hx'.symm.trans hy'
        have hE : ¬ ((fun x : Finset α => x.erase a) '' A).Countable := by
          intro he
          exact ha (Set.countable_of_injective_of_countable_image hinj he)
        obtain ⟨U, hUE, hU, r, hr⟩ := ih hE (by
          rintro y ⟨x, hx, rfl⟩
          change (x.erase a).card ≤ n
          have hlt := Finset.card_erase_lt_of_mem hx.2
          have hle := hn x hx.1
          omega)
        let T : Set (Finset α) := {x ∈ A | x.erase a ∈ U}
        have hTU : U ⊆ (fun x : Finset α => x.erase a) '' T := by
          intro y hy
          obtain ⟨x, hx, he⟩ := hUE hy
          exact ⟨x, ⟨hx, by simpa only [he] using hy⟩, he⟩
        refine ⟨T, fun x hx => hx.1.1, ?_, insert a r, ?_⟩
        · intro ht
          exact hU ((ht.image _).mono hTU)
        · intro x hx y hy hne
          have he : x.erase a ∩ y.erase a = r :=
            hr hx.2 hy.2 (fun he => hne (hinj hx.1 hy.1 he))
          ext b
          by_cases hb : b = a
          · subst b
            simp [hx.1.2, hy.1.2]
          · have hb' : b ∈ x.erase a ∩ y.erase a ↔ b ∈ r := by rw [he]
            simpa [Finset.mem_inter, Finset.mem_erase, hb] using hb'

/-- Every uncountable set of finite subsets of an arbitrary type has an
uncountable delta subsystem with a finite root. No CH is used. -/
theorem exists_uncountable_deltaSystem {α : Type*} [DecidableEq α] {S : Set (Finset α)}
    (hS : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧ ∃ r : Finset α,
      T.Pairwise (fun x y => x ∩ y = r) := by
  classical
  have hex : ∃ n : ℕ, ¬ {x ∈ S | x.card = n}.Countable := by
    by_contra h
    push Not at h
    apply hS
    apply (Set.countable_iUnion h).mono
    intro x hx
    exact Set.mem_iUnion.mpr ⟨x.card, hx, rfl⟩
  obtain ⟨n, hn⟩ := hex
  obtain ⟨T, hT, hTc, r, hr⟩ := exists_uncountable_deltaSystem_of_card_le n hn
    (fun x hx => hx.2.le)
  exact ⟨T, fun x hx => (hT hx).1, hTc, r, hr⟩

/-- An uncountable set cannot be partitioned into countably many countable
fibers. This is the countable-color step used after finding a delta system. -/
theorem exists_uncountable_fiber_on {α β : Type*} [Countable β]
    {S : Set α} (hS : ¬ S.Countable) (f : α → β) :
    ∃ b, ¬ {x ∈ S | f x = b}.Countable := by
  classical
  by_contra h
  push Not at h
  apply hS
  apply (Set.countable_iUnion h).mono
  intro x hx
  exact Set.mem_iUnion.mpr ⟨f x, hx, rfl⟩

/-- Countable fibers over a countable image give a countable domain subset. -/
theorem countable_of_countable_image_fibers {α β : Type*} {S : Set α}
    (f : α → β) (hi : (f '' S).Countable)
    (hf : ∀ b, {x ∈ S | f x = b}.Countable) : S.Countable := by
  apply (hi.biUnion (fun b _ => hf b)).mono
  intro x hx
  exact Set.mem_iUnion.mpr ⟨f x, Set.mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, hx, rfl⟩⟩

end TuringJump.Models
