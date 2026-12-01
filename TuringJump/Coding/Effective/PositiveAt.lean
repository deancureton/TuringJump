module

public import TuringJump.Coding.Effective.Positive

/-! Positive coding at one infinite column of an arbitrary array. Other columns
may be empty and no joint presentation of the array is required. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Every fixed tail of the actual left union defeats reduction to this column.
The auxiliary filled array is used only to obtain dense finite extensions. -/
theorem effectiveUnion_columnSet_not_reducible_at (B : Set ℕ) (A : ℕ → Set ℕ)
    (k L : ℕ) (hAk : (A k).Infinite) (hAB : SetReducible (A k) B) :
    ¬ SetReducible (columnSet (effectiveUnionSet B A false) hAk k L) (A k) := by
  classical
  let F : ℕ → Set ℕ := fun i => if i = k then A k else Set.univ
  have hF : ∀ i, (F i).Infinite := by
    intro i
    by_cases hi : i = k
    · simpa [F, hi] using hAk
    · simpa [F, hi] using Set.infinite_univ (α := ℕ)
  have hFk : F k = A k := by simp [F]
  have hAF : ∀ i, A i ⊆ F i := by
    intro i x hx
    by_cases hi : i = k
    · simpa [F, hi] using hx
    · simp [F, hi]
  intro hr
  obtain ⟨e,he⟩ := (RelativeCode.recursiveIn_iff_exists_evalNat _ _).mp hr
  obtain ⟨m,v,hready,hd⟩ := effectiveService_meets_rawDense B A
    (rawDiagonalRequirement F hF k L e)
    (relativeRE_rawDiagonalRequirement B F hF k L e (hFk ▸ hAB)) (by
      intro p hp
      obtain ⟨q, hq, hd⟩ := rawDiagonalRequirement_dense F hF k L e p hp
      refine ⟨q, ?_, hd⟩
      rcases hq with ⟨hqv, hpv, hl, hr, hc, ha⟩
      exact ⟨hqv, hpv, hl, hr, hc, fun i hi hlo hk hx =>
        ha i hi hlo hk (hAF _ hx)⟩)
  simp only [rawDiagonalRequirement, hFk] at hd
  rcases hd with ⟨n,hn⟩ | ⟨n,y,hy,hi,hne⟩
  · exact hn (by rw [he]; exact Part.some_dom _)
  · have hyval : y = characteristic
        (columnSet (effectiveUnionSet B A false) hAk k L) n := by
      rw [he] at hy
      exact Part.mem_some_iff.mp hy
    have hprefix := effectiveService_output_extends B A m v hready false _ hi
    simp only [Bool.false_eq_true, ↓reduceIte] at hprefix
    have hbit : PairedCondition.diagonalBit
        (wordBits (effectiveServiceOutput B A m v).1
          (PairedCondition.diagonalLocation hAk k L n)) =
        characteristic (columnSet (effectiveUnionSet B A false) hAk k L) n := by
      rw [← hprefix]
      classical
      simp [PairedCondition.diagonalBit, characteristic, columnSet,
        effectiveUnionSet, PairedCondition.diagonalLocation]
    exact hne (hbit.trans hyval.symm)

/-- Positive coding for a single infinite B-computable column, using both actual
priority unions of the original array. -/
theorem effectiveUnion_positiveAt (B : Set ℕ) (A : ℕ → Set ℕ)
    (k : ℕ) (hAk : (A k).Infinite) (hAB : SetReducible (A k) B) :
    ∃ C : Set ℕ,
      SetReducible C (setJoin (effectiveUnionSet B A false) (A k)) ∧
      SetReducible C (setJoin (effectiveUnionSet B A true) (A k)) ∧
      ¬ SetReducible C (A k) := by
  obtain ⟨L,hL⟩ := effectiveUnion_eventual_agreement B A k
  refine ⟨columnSet (effectiveUnionSet B A false) hAk k L,
    columnSet_reducible _ hAk k L, ?_,
    effectiveUnion_columnSet_not_reducible_at B A k L hAk hAB⟩
  have heq : columnSet (effectiveUnionSet B A false) hAk k L =
      columnSet (effectiveUnionSet B A true) hAk k L := by
    ext n
    have ht := tailEnum_spec hAk k L n
    exact Iff.of_eq (congrArg (fun b => b = true) (hL _ ht.1 ht.2))
  rw [heq]
  exact columnSet_reducible _ hAk k L

end TuringJump.Coding
