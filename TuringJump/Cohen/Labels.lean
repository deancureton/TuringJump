module

public import TuringJump.Cohen.Columns
public import TuringJump.Cohen.Removal
public import TuringJump.Degrees.Computable

/-! # Actual low independent labels for countable degree coding -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump

/-- A finite join of labeled columns; the empty join is the computable set. -/
def finiteColumnJoin (G : Set ℕ) : List ℕ → Set ℕ
  | [] => ∅
  | i :: J => setJoin (column G i) (finiteColumnJoin G J)

theorem finiteColumnJoin_reducible_iff (G : Set ℕ) (J : List ℕ) (B : Set ℕ) :
    SetReducible (finiteColumnJoin G J) B ↔ ∀ i ∈ J, SetReducible (column G i) B := by
  induction J with
  | nil =>
    simp only [finiteColumnJoin, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      iff_true]
    exact (show ClassicalDegree.ofSet ∅ ≤ ClassicalDegree.ofSet B from bot_le)
  | cons i J ih =>
    simp only [finiteColumnJoin, setJoin_reducible_iff, ih, List.forall_mem_cons]

theorem column_reducible_finiteColumnJoin (G : Set ℕ) (J : List ℕ) {i : ℕ}
    (hi : i ∈ J) : SetReducible (column G i) (finiteColumnJoin G J) :=
  (finiteColumnJoin_reducible_iff G J _).mp (SetReducible.refl _) i hi

theorem finiteColumnJoin_reducible (G : Set ℕ) (J : List ℕ) :
    SetReducible (finiteColumnJoin G J) G :=
  (finiteColumnJoin_reducible_iff G J G).mpr (fun i _ => column_reducible G i)

/-- Full generic label order law, with genuine oracle removal and omitted-column
diagonalization. Repeated labels and the empty finite join are allowed. -/
theorem FiniteHaltingGeneric.label_order_iff {A G X Y : Set ℕ}
    (hg : FiniteHaltingGeneric A G) (hX : SetReducible X A) (hY : SetReducible Y A)
    (i : ℕ) (J : List ℕ) :
    SetReducible (setJoin X (column G i)) (setJoin Y (finiteColumnJoin G J)) ↔
      SetReducible X Y ∧ i ∈ J := by
  constructor
  · intro h
    have htoG : SetReducible (setJoin Y (finiteColumnJoin G J)) (setJoin Y G) :=
      setJoin_reducible (setReducible_setJoin_left _ _)
        ((finiteColumnJoin_reducible G J).trans (setReducible_setJoin_right _ _))
    have hXY := hg.remove_oracle hX hY
      ((setReducible_setJoin_left X _).trans (h.trans htoG))
    refine ⟨hXY, ?_⟩
    by_contra hi
    have hfin : SetReducible (finiteColumnJoin G J) (omitColumn G i) :=
      (finiteColumnJoin_reducible_iff G J _).mpr (fun j hj =>
        column_reducible_omitColumn G (fun he => hi (he ▸ hj)))
    have hright : SetReducible (setJoin Y (finiteColumnJoin G J))
        (setJoin A (omitColumn G i)) :=
      setJoin_reducible (hY.trans (setReducible_setJoin_left _ _))
        (hfin.trans (setReducible_setJoin_right _ _))
    exact hg.column_not_reducible i
      ((setReducible_setJoin_right X _).trans (h.trans hright))
  · rintro ⟨hXY, hi⟩
    exact setJoin_reducible
      (hXY.trans (setReducible_setJoin_left _ _))
      ((column_reducible_finiteColumnJoin G J hi).trans (setReducible_setJoin_right _ _))


/-- Construct the actual low label family from the original single base set. -/
theorem exists_low_cohen_labels (A : Set ℕ) :
    ∃ G : Set ℕ, CohenGeneric A G ∧ SetReducible G (setJump A) ∧
      SetEquivalent (setJump (setJoin A G)) (setJump A) ∧
      ∀ X Y : Set ℕ, SetReducible X A → SetReducible Y A → ∀ i J,
        (SetReducible (setJoin X (column G i)) (setJoin Y (finiteColumnJoin G J)) ↔
          SetReducible X Y ∧ i ∈ J) := by
  refine ⟨lowGenericComplement A, cohenGeneric_lowGenericComplement A,
    lowGenericComplement_reducible_jump A, jump_join_lowGenericComplement_equivalent A, ?_⟩
  intro X Y hX hY i J
  exact (finiteHaltingGeneric_lowGenericComplement A).label_order_iff hX hY i J

end TuringJump
