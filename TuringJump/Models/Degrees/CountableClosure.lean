module

public import TuringJump.Degrees.CountableLowerCone
public import TuringJump.Degrees.Join
public import TuringJump.Computability.Jump

/-! # Actual countable arithmetic closure of a family of reals

The stages adjoin actual lower cones, binary joins and jumps. No effectiveness
of the enumeration of total programs, or internal model absoluteness, is assumed.
-/

@[expose] public section

namespace TuringJump

def arithmeticClosureStep (R : Set (Set ℕ)) : Set (Set ℕ) :=
  R ∪ (⋃ X ∈ R, {Y | SetReducible Y X}) ∪ Set.image2 setJoin R R ∪ setJump '' R

private theorem countable_arithmeticClosureStep {R : Set (Set ℕ)} (hR : R.Countable) :
    (arithmeticClosureStep R).Countable :=
  ((hR.union (hR.biUnion fun X _ => countable_setReducible X)).union
    (hR.image2 hR setJoin)).union (hR.image setJump)

def arithmeticClosureStage (R : Set (Set ℕ)) : ℕ → Set (Set ℕ)
  | 0 => R ∪ {∅}
  | n + 1 => arithmeticClosureStep (arithmeticClosureStage R n)

private theorem stage_subset_step (R : Set (Set ℕ)) (n : ℕ) :
    arithmeticClosureStage R n ⊆ arithmeticClosureStage R (n + 1) := by
  intro X hX
  exact Or.inl (Or.inl (Or.inl hX))

private theorem stage_mono (R : Set (Set ℕ)) : Monotone (arithmeticClosureStage R) :=
  monotone_nat_of_le_succ (stage_subset_step R)

/-- The actual closure of R under lower cones, joins and jumps, including zero. -/
def arithmeticClosure (R : Set (Set ℕ)) : Set (Set ℕ) := ⋃ n, arithmeticClosureStage R n

theorem countable_arithmeticClosure {R : Set (Set ℕ)} (hR : R.Countable) :
    (arithmeticClosure R).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hR.union (Set.countable_singleton _)
  | succ n ih => exact countable_arithmeticClosureStep ih

theorem subset_arithmeticClosure (R : Set (Set ℕ)) : R ⊆ arithmeticClosure R := by
  intro X hX
  exact Set.mem_iUnion.mpr ⟨0, Or.inl hX⟩

theorem empty_mem_arithmeticClosure (R : Set (Set ℕ)) : ∅ ∈ arithmeticClosure R :=
  Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩

theorem reducible_mem_arithmeticClosure {R : Set (Set ℕ)} {X Y : Set ℕ}
    (hX : X ∈ arithmeticClosure R) (hYX : SetReducible Y X) :
    Y ∈ arithmeticClosure R := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
  apply Set.mem_iUnion.mpr
  refine ⟨n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
  exact Set.mem_iUnion.mpr ⟨X, Set.mem_iUnion.mpr ⟨hn, hYX⟩⟩

theorem join_mem_arithmeticClosure {R : Set (Set ℕ)} {X Y : Set ℕ}
    (hX : X ∈ arithmeticClosure R) (hY : Y ∈ arithmeticClosure R) :
    setJoin X Y ∈ arithmeticClosure R := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hY
  apply Set.mem_iUnion.mpr
  refine ⟨max n m + 1, Or.inl (Or.inr ?_)⟩
  exact ⟨X, stage_mono R (Nat.le_max_left n m) hn,
    Y, stage_mono R (Nat.le_max_right n m) hm, rfl⟩

theorem jump_mem_arithmeticClosure {R : Set (Set ℕ)} {X : Set ℕ}
    (hX : X ∈ arithmeticClosure R) : setJump X ∈ arithmeticClosure R := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hX
  exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr ⟨X, hn, rfl⟩⟩


end TuringJump
