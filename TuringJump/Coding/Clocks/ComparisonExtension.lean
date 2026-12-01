module

public import TuringJump.Coding.Binary.DenseGeneric

/-! An actual unbounded clock fiber and finite-prefix continuity force a
comparison on two original generic cylinders. -/

@[expose] public section
namespace TuringJump.Coding
open Forcing BinaryGeneric

/-- The one-comparison extension used by the four-clock construction. This
lemma proves its finite steering step; it does not assume or assert density
of the full four-clock coding map. -/
theorem exists_clock_comparison_extension
    (Q : ℕ → Set (List Bool)) (hd : ∀ i, Dense (Q i)) (ho : ∀ i, Open (Q i))
    (F : Set ℕ → ℕ → ℕ) (start w₀ w₁ : List Bool)
    (hw₀ : start <+: w₀) (hw₁ : start <+: w₁)
    (hstrict : ∀ H, (∀ i, Meets H (Q i)) → InitialSegment start (setReal H) → StrictMono (F H))
    (hcont : ∀ H, (∀ i, Meets H (Q i)) → InitialSegment start (setReal H) → ∀ N,
      ∃ m, ∀ K, (∀ i, Meets K (Q i)) → InitialSegment start (setReal K) →
        InitialSegment (realPrefix (setReal H) m) (setReal K) → ∀ i < N, F H i = F K i)
    (n k : ℕ) (hnk : n ≤ k)
    (hunbounded : ∀ b, ∃ H, (∀ i, Meets H (Q i)) ∧ InitialSegment w₀ (setReal H) ∧ b < F H n) :
    ∃ v₀ v₁ : List Bool, w₀ <+: v₀ ∧ w₁ <+: v₁ ∧
      ∀ K₀ K₁, (∀ i, Meets K₀ (Q i)) → (∀ i, Meets K₁ (Q i)) →
        InitialSegment v₀ (setReal K₀) → InitialSegment v₁ (setReal K₁) → F K₁ k < F K₀ k := by
  obtain ⟨H₁,hwH₁,hH₁⟩ := exists_generic_extending w₁ Q hd ho
  have hs₁ := hwH₁.of_prefix hw₁
  obtain ⟨m₁,hm₁⟩ := hcont H₁ hH₁ hs₁ (k+1)
  obtain ⟨H₀,hH₀,hwH₀,hlarge⟩ := hunbounded (F H₁ k)
  have hs₀ := hwH₀.of_prefix hw₀
  have hcomp : F H₁ k < F H₀ k := hlarge.trans_le ((hstrict H₀ hH₀ hs₀).monotone hnk)
  obtain ⟨m₀,hm₀⟩ := hcont H₀ hH₀ hs₀ (k+1)
  let v₀ := realPrefix (setReal H₀) (max w₀.length m₀)
  let v₁ := realPrefix (setReal H₁) (max w₁.length m₁)
  have hwv₀ : w₀ <+: v₀ := hwH₀.prefix_realPrefix (Nat.le_max_left _ _)
  have hwv₁ : w₁ <+: v₁ := hwH₁.prefix_realPrefix (Nat.le_max_left _ _)
  refine ⟨v₀,v₁,hwv₀,hwv₁,?_⟩
  intro K₀ K₁ hK₀ hK₁ hv₀ hv₁
  have he₀ := hm₀ K₀ hK₀ ((hv₀.of_prefix hwv₀).of_prefix hw₀)
    (hv₀.of_prefix ((realPrefix_initialSegment (setReal H₀) m₀).prefix_realPrefix
      (by simp only [realPrefix_length]; exact Nat.le_max_right _ _))) k (by omega)
  have he₁ := hm₁ K₁ hK₁ ((hv₁.of_prefix hwv₁).of_prefix hw₁)
    (hv₁.of_prefix ((realPrefix_initialSegment (setReal H₁) m₁).prefix_realPrefix
      (by simp only [realPrefix_length]; exact Nat.le_max_right _ _))) k (by omega)
  simpa only [he₀,he₁] using hcomp

end TuringJump.Coding
