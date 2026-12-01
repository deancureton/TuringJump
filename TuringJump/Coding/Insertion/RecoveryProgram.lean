module

public import TuringJump.Cohen.Insertion.ComplementRecovery
public import TuringJump.Coding.Insertion.UniversalRequirements
public import TuringJump.Coding.Binary.FactorRequirements
public import TuringJump.Coding.Generic.CoverCylinder
public import TuringJump.Coding.Index.Presentation
public import TuringJump.Coding.Binary.DenseRequirements

/-! Select an actual complementary-insertion recovery program on a dense cylinder. Only degree
preservation on the original generic family is used; the initial representation is a hypothesis.
-/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree Forcing BinaryGeneric CohenInsertion

/-- Even sources meet the original requirements; odd masks meet all-source
insertion requirements and actual Cohen decisions. -/
def insertionRecoveryRequirements (D : ℕ → Set (List Bool)) (n : ℕ) :
    Set (List Bool) :=
  bif n.bodd then
    oddPullback (bif n.div2.bodd then cohenRequirement ∅ n.div2.div2
      else universalInsertionRequirements D n.div2.div2)
  else evenPullback (D n.div2)

theorem insertionRecoveryRequirements_dense (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n)) (n : ℕ) :
    Dense (insertionRecoveryRequirements D n) := by
  dsimp [insertionRecoveryRequirements]
  cases n.bodd
  · exact evenPullback_dense (hd _)
  · apply oddPullback_dense
    cases n.div2.bodd
    · exact universalInsertionRequirements_dense D hd ho _
    · exact wordDecision_dense _

theorem insertionRecoveryRequirements_open (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n)) (n : ℕ) :
    Open (insertionRecoveryRequirements D n) := by
  dsimp [insertionRecoveryRequirements]
  cases n.bodd
  · exact evenPullback_open (ho _)
  · apply oddPullback_open
    cases n.div2.bodd
    · exact universalInsertionRequirements_open D hd ho _
    · exact wordDecision_open _

/-- All semantic premises for complementary recovery hold for every generic
of the constructed family, including the same actual source and mask. -/
theorem insertionRecoveryRequirements_semantics (D : ℕ → Set (List Bool))
    (H : Set ℕ) (hH : ∀ n, Meets H (insertionRecoveryRequirements D n)) :
    (∀ n, Meets (evenPart H) (D n)) ∧
    (∀ X n, Meets (insertSet X (oddPart H)) (D n)) ∧
    (oddMask (setReal (oddPart H))).Infinite := by
  have hU : ∀ n, Meets (oddPart H) (universalInsertionRequirements D n) := by
    intro n
    apply meets_oddStream
    simpa [insertionRecoveryRequirements] using hH (Nat.bit true (Nat.bit false n))
  have hC : CohenGeneric ∅ (oddPart H) := cohenGeneric_of_meets _ _ (by
    intro n
    apply meets_oddStream
    simpa [insertionRecoveryRequirements] using hH (Nat.bit true (Nat.bit true n)))
  refine ⟨?_, meets_insertSet_of_meets_universalInsertionRequirements D _ hU,
    oddMask_infinite_of_generic hC⟩
  intro n
  apply meets_evenStream
  simpa [insertionRecoveryRequirements] using hH (Nat.bit false n)

/-- A single actual numeric program recovers the represented source from the
represented complementary insertions throughout a family dense in a cylinder.
The program is selected from completeness, rather than assumed uniform. -/
theorem exists_dense_insertionRecovery_program
    (pi : ClassicalDegree ≃o ClassicalDegree) (F0 : Set ℕ → Set ℕ)
    (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ Q : ℕ → Set (List Bool), (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      ∃ (e : ℕ) (p : List Bool) (E : Set (Set ℕ)), DenseInCylinder E p ∧
        ∀ H ∈ E, (∀ n, Meets H (Q n)) ∧
          (∀ n, Meets (evenPart H) (D n)) ∧
          (∀ n, Meets (insertSet (evenPart H) (oddPart H)) (D n)) ∧
          (∀ n, Meets (insertSet (evenPart H)ᶜ (oddPart H)) (D n)) ∧
          (oddMask (setReal (oddPart H))).Infinite ∧
          (RelativeCode.ofNat e).eval
            (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
              (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) =
            oracle (F0 (evenPart H)) := by
  let Q := insertionRecoveryRequirements D
  have hqd := insertionRecoveryRequirements_dense D hd ho
  have hqo := insertionRecoveryRequirements_open D hd ho
  let E : ℕ → Set (Set ℕ) := fun e => {H | (∀ n, Meets H (Q n)) ∧
    (RelativeCode.ofNat e).eval
      (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
        (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) = oracle (F0 (evenPart H))}
  have hcover : ∀ H, (∀ n, Meets H (Q n)) → ∃ e, H ∈ E e := by
    intro H hH
    obtain ⟨hX, hi, hm⟩ := insertionRecoveryRequirements_semantics D H hH
    have hr := source_reducible_complementary_insertions (evenPart H) (oddPart H) hm
    have hle := pi.monotone ((ofSet_le_iff _ _).mpr hr)
    have hrep : SetReducible (F0 (evenPart H))
        (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
          (F0 (insertSet (evenPart H)ᶜ (oddPart H)))) := by
      apply (ofSet_le_iff _ _).mp
      rw [hDegree _ hX, ← ofSet_sup, hDegree _ (hi _), hDegree _ (hi _), ← pi.map_sup]
      exact hle
    obtain ⟨e, he, hs⟩ := exists_totalBinary_index hrep
    refine ⟨e, hH, ?_⟩
    simpa only [hs, RelativeCode.evalNat] using evalNat_eq_oracle_indexedSet _ e he
  obtain ⟨e, p, hp⟩ := exists_dense_cylinder_of_generic_cover Q hqd hqo E hcover
  refine ⟨Q, fun n => ⟨hqd n, hqo n⟩, e, p, E e, hp, ?_⟩
  intro H hH
  obtain ⟨hX, hi, hm⟩ := insertionRecoveryRequirements_semantics D H hH.1
  exact ⟨hH.1, hX, hi _, hi _, hm, hH.2⟩

end TuringJump.Coding
