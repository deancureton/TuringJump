module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.Infix

/-! Finite refinement below the first index with a persistent failure. This is
pure prefix logic: the global failure hypothesis must be supplied separately. -/

@[expose] public section
namespace TuringJump.Coding

/-- A prefix-monotone family with a globally failing index has a cylinder on
which some index fails persistently while every earlier index has a bound. -/
theorem exists_first_persistent_failure
    (B : List Bool → ℕ → ℕ → Prop)
    (hmono : ∀ {t u n b}, t <+: u → B t n b → B u n b)
    (h : ∃ n, ∀ t b, ¬ B t n b) :
    ∃ n t, (∀ u b, ¬ B (t ++ u) n b) ∧ ∀ k < n, ∃ b, B t k b := by
  classical
  let P : ℕ → Prop := fun n => ∃ t, ∀ u b, ¬ B (t ++ u) n b
  have hex : ∃ n, P n := by
    obtain ⟨n, hn⟩ := h
    exact ⟨n, [], fun u b => by simpa using hn u b⟩
  let n := Nat.find hex
  obtain ⟨t₀, ht₀⟩ := Nat.find_spec hex
  have hdense : ∀ k < n, ∀ v : List Bool, ∃ u b, B (v ++ u) k b := by
    intro k hk v
    by_contra hn
    apply Nat.find_min hex hk
    exact ⟨v, by simpa only [not_exists] using hn⟩
  have refine_prefix : ∀ m, m ≤ n → ∃ t : List Bool,
      t₀ <+: t ∧ ∀ k < m, ∃ b, B t k b := by
    intro m
    induction m with
    | zero =>
        intro _
        exact ⟨t₀, ⟨[], by simp⟩, by simp⟩
    | succ m ih =>
        intro hm
        obtain ⟨v, hv, hbounds⟩ := ih (Nat.le_of_succ_le hm)
        obtain ⟨u, b, hb⟩ := hdense m (Nat.lt_of_succ_le hm) v
        refine ⟨v ++ u, hv.trans (List.prefix_append _ _), ?_⟩
        intro k hk
        by_cases he : k = m
        · subst k
          exact ⟨b, hb⟩
        · obtain ⟨c, hc⟩ := hbounds k (by omega)
          exact ⟨c, hmono (List.prefix_append _ _) hc⟩
  obtain ⟨t, ht, hbounds⟩ := refine_prefix n le_rfl
  obtain ⟨v, rfl⟩ := ht
  refine ⟨n, t₀ ++ v, ?_, hbounds⟩
  intro u b
  simpa only [List.append_assoc] using ht₀ (v ++ u) b

end TuringJump.Coding
