module

public import TuringJump.Coding.Generic.CoverCylinder
public import TuringJump.Coding.Binary.DenseRequirements
public import TuringJump.Coding.Index.Presentation
public import TuringJump.Cohen.ProductGeneric

/-! Select one actual oracle program from generic degree coverage. The coverage hypothesis is used
only for this selection step; this lemma assumes the coverage property. -/

@[expose] public section
namespace TuringJump.Coding.GenericProgramSelection

open Forcing BinaryGeneric

/-- The output-one set of the actual indexed program with oracle `B ⊕ H`. -/
def computedSet (B : Set ℕ) (e : ℕ) (H : Set ℕ) : Set ℕ :=
  indexedSet (setJoin B H) e

/-- The actual generics on which a particular total binary program witnesses
membership in `C` and permits recovery of the generic over the base. -/
def programFamily (B : Set ℕ) (C : Set (ℕ → Bool)) (e : ℕ) : Set (Set ℕ) :=
  {H | CohenGeneric B H ∧ TotalBinary (setJoin B H) e ∧
    setReal (computedSet B e H) ∈ C ∧
    SetReducible H (setJoin B (computedSet B e H))}

/-- Countable generic degree coverage selects an actual program whose witness
family is dense in a cylinder. No effectiveness of `C` is assumed. -/
theorem exists_dense_program_family (B : Set ℕ) (C : Set (ℕ → Bool))
    (Q : ℕ → Set (List Bool)) (hD : ∀ n, Dense (Q n)) (hO : ∀ n, Open (Q n))
    (hcover : ∀ H, (∀ n, Meets H (Q n)) → CohenGeneric B H →
      ∃ Y, setReal Y ∈ C ∧ SetReducible Y (setJoin B H) ∧
        SetReducible H (setJoin B Y)) :
    ∃ e p, DenseInCylinder (programFamily B C e) p := by
  let R : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then cohenRequirement B n.div2 else Q n.div2
  have hRD (n : ℕ) : Dense (R n) := by
    dsimp [R]; cases n.bodd
    · exact hD _
    · exact wordDecision_dense _
  have hRO (n : ℕ) : Open (R n) := by
    dsimp [R]; cases n.bodd
    · exact hO _
    · exact wordDecision_open _
  apply exists_dense_cylinder_of_generic_cover R hRD hRO (programFamily B C)
  intro H hH
  have hHQ (n) : Meets H (Q n) := by
    simpa [R] using hH (Nat.bit false n)
  have hHC : CohenGeneric B H := cohenGeneric_of_meets B H (fun e => by
    simpa [R] using hH (Nat.bit true e))
  obtain ⟨Y, hYC, hY, hHY⟩ := hcover H hHQ hHC
  obtain ⟨e, he, hset⟩ := exists_totalBinary_index hY
  refine ⟨e, hHC, he, ?_, ?_⟩
  · simpa [computedSet, hset] using hYC
  · simpa [computedSet, hset] using hHY

/-- Selection of a program together with its evaluation and semantic properties. `F` is the
program's output-one set, with totality certified on `E`. -/
theorem exists_dense_program (B : Set ℕ) (C : Set (ℕ → Bool))
    (Q : ℕ → Set (List Bool)) (hD : ∀ n, Dense (Q n)) (hO : ∀ n, Open (Q n))
    (hcover : ∀ H, (∀ n, Meets H (Q n)) → CohenGeneric B H →
      ∃ Y, setReal Y ∈ C ∧ SetReducible Y (setJoin B H) ∧
        SetReducible H (setJoin B Y)) :
    ∃ (e : ℕ) (p : List Bool) (E : Set (Set ℕ)) (F : Set ℕ → Set ℕ),
      DenseInCylinder E p ∧
      (∀ H ∈ E, (RelativeCode.ofNat e).eval (oracle (setJoin B H)) = oracle (F H)) ∧
      (∀ H ∈ E, ¬ SetReducible H B) ∧
      (∀ H ∈ E, SetReducible H (setJoin B (F H))) ∧
      (∀ H ∈ E, setReal (F H) ∈ C) := by
  obtain ⟨e, p, hp⟩ := exists_dense_program_family B C Q hD hO hcover
  refine ⟨e, p, programFamily B C e, computedSet B e, hp, ?_, ?_, ?_, ?_⟩
  · intro H hH
    exact evalNat_eq_oracle_indexedSet (setJoin B H) e hH.2.1
  · intro H hH
    exact hH.1.finiteHaltingGeneric.not_setReducible
  · intro H hH
    exact hH.2.2.2
  · intro H hH
    exact hH.2.2.1

end TuringJump.Coding.GenericProgramSelection
