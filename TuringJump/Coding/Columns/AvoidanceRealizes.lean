module

public import TuringJump.Coding.Columns.Avoidance
public import TuringJump.Coding.Columns.ChoiceTree

/-! Avoidance is sound for every actual real realizing a protected-column condition. -/

@[expose] public section
namespace TuringJump.Coding.ColumnCondition
open Forcing Inversion

/-- Every sufficiently long prefix of a realizing real respects the condition. -/
theorem realizesCondition_compatible_prefix {A : ℕ → Set ℕ} {B : Set ℕ}
    {p : ColumnCondition} (hReal : RealizesCondition A B p) (k : ℕ)
    (hk : p.length ≤ k) : Compatible A p (realPrefix (setReal B) k) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [realPrefix] using hk
  · intro i hi
    have hi' : i < p.length := by simpa using hi
    rw [wordBits_wordList _ _ hi']
    simpa [wordBits, realPrefix, List.getD, hi'.trans_le hk] using
      (hReal.1 ⟨i, hi'⟩)
  · intro n hn hlo hc
    have he := hReal.2 n.unpair.1 n.unpair.2 hc (by simpa using hlo)
    simpa [wordBits, realPrefix, List.getD,
      show n < k by simpa [realPrefix] using hn] using he

/-- A realized avoidance condition prevents the indicated computation, without
requiring any presentation of the real as a growing chain. -/
theorem avoids_realizes_not_computes {A : ℕ → Set ℕ} {B : Set ℕ}
    {p : ColumnCondition} (Y X : Set ℕ) (c : RelativeCode)
    (hReal : RealizesCondition A B p) (hAvoid : Avoids A Y X c p) :
    c.eval (oracle (setJoin Y B)) ≠ oracle X := by
  intro he
  rcases hAvoid with ⟨n, y, hy, hne⟩ | ⟨n, hn⟩
  · have hp : InitialSegment p.wordList (setReal B) := by
      intro i hi
      have hi' : i < p.length := by simpa using hi
      simpa [wordList, List.getD, hi'] using (hReal.1 ⟨i, hi'⟩).symm
    have ht := eval_partialJoinOracle_sound Y B hp c hy
    rw [he] at ht
    exact hne ((mem_oracle_iff X n y).mp ht)
  · have ht : characteristic X n ∈ c.eval (oracle (setJoin Y B)) n := by
      rw [he]
      exact Part.mem_some _
    obtain ⟨k, hk, hy⟩ := eval_finite_prefix_beyond Y B c ht p.length
    exact hn _ (realizesCondition_compatible_prefix hReal k hk)
      (Part.dom_iff_mem.mpr ⟨_, hy⟩)

end TuringJump.Coding.ColumnCondition
