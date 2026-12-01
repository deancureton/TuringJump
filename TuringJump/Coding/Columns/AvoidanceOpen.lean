module

public import TuringJump.Coding.Columns.Avoidance
public import TuringJump.Coding.Columns.ChoiceTree

/-! Downward openness of the actual protected-column avoidance requirements. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition

/-- A word compatible with a stronger condition respects the weaker condition,
even when the stronger condition has committed additional columns. -/
theorem compatible_mono (A : ℕ → Set ℕ) {q p : ColumnCondition}
    (h : Stronger A q p) {τ : List Bool} (hτ : Compatible A q τ) :
    Compatible A p τ := by
  have ht := stronger_trans A ((compatible_iff_stronger A q τ).mp hτ) h
  simpa only [wordList_conditionOfWord] using compatible_wordList_of_stronger A ht

private theorem eval_wordExtends (Y : Set ℕ) (c : RelativeCode)
    {σ τ : List Bool} (h : wordExtends τ σ) {n y : ℕ}
    (hy : y ∈ c.eval (partialJoinOracle Y σ) n) :
    y ∈ c.eval (partialJoinOracle Y τ) n := by
  apply RelativeCode.eval_mono_oracle (fun a z hz => ?_) c hy
  cases hb : a.bodd with
  | false => simpa [partialJoinOracle, hb] using hz
  | true =>
    simp only [partialJoinOracle, hb, Bool.cond_true, Part.mem_coe, Option.mem_map] at hz ⊢
    obtain ⟨b, hbit, hout⟩ := hz
    obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp (Option.mem_def.mp hbit)
    refine ⟨b, Option.mem_def.mpr (List.getElem?_eq_some_iff.mpr
      ⟨hi.trans_le h.1, ?_⟩), hout⟩
    have he := h.2 a.div2 hi
    simpa [wordBits, List.getD, hi, hi.trans_le h.1, hv] using he

/-- Both a finite wrong answer and forced divergence persist under strengthening. -/
theorem avoids_mono (A : ℕ → Set ℕ) (Y X : Set ℕ) (c : RelativeCode)
    {q p : ColumnCondition} (h : Stronger A q p) (ha : Avoids A Y X c p) :
    Avoids A Y X c q := by
  rcases ha with ⟨n, y, hy, hne⟩ | ⟨n, hn⟩
  · exact Or.inl ⟨n, y,
      eval_wordExtends Y c (compatible_wordList_of_stronger A h).1 hy, hne⟩
  · exact Or.inr ⟨n, fun τ hτ => hn τ (compatible_mono A h hτ)⟩


end TuringJump.Coding.ColumnCondition
