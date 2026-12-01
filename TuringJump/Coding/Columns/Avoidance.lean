module

public import TuringJump.Coding.Columns.Recovery

/-! Negative density and simultaneous diagonalization for actual column unions. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition
open Encodable Forcing Inversion

def Avoids (A : ℕ → Set ℕ) (Y X : Set ℕ) (c : RelativeCode)
    (q : ColumnCondition) : Prop :=
  (∃ n y, y ∈ c.eval (partialJoinOracle Y q.wordList) n ∧
    y ≠ characteristic X n) ∨
  ∃ n, ∀ τ, Compatible A q τ → ¬ (c.eval (partialJoinOracle Y τ) n).Dom

theorem dense_avoids (A : ℕ → Set ℕ) (Y X : Set ℕ) (c : RelativeCode)
    (hcone : ∀ p : ColumnCondition, ∃ B, SetReducible Y B ∧
      (∀ i < p.commitment, SetReducible (A i) B) ∧ ¬ SetReducible X B) :
    Dense A {q | Avoids A Y X c q} := by
  intro p
  obtain ⟨B,hY,hA,hX⟩ := hcone p
  obtain ⟨τ,hτ,n,y,hy,hne⟩ | hdiv := disagreement_or_divergence B Y X A p c hY hA hX
  · exact ⟨conditionOfWord τ p.commitment, (compatible_iff_stronger A p τ).mp hτ,
      Or.inl ⟨n,y,by simpa using hy,hne⟩⟩
  · exact ⟨p,stronger_refl A p,Or.inr hdiv⟩

end TuringJump.Coding.ColumnCondition
