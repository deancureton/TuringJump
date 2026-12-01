module

public import TuringJump.Coding.Insertion.RecoveryComposition
public import TuringJump.Coding.GenericPrograms.Agreement
public import TuringJump.Coding.GenericPrograms.Totality

/-! Actual recovery on every generic in an original cylinder. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion

/-- The recovery program and the dense open family are constructed from the
original representation hypotheses. The cylinder contains an actual generic,
and recovery holds for every generic there, with all original meeting semantics. -/
theorem exists_generic_insertionRecovery
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) →
      c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ (e : ℕ) (p : List Bool) (Q : ℕ → Set (List Bool)),
      (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      (∃ H : Set ℕ, InitialSegment p (setReal H) ∧ ∀ n, Meets H (Q n)) ∧
      ∀ H : Set ℕ, InitialSegment p (setReal H) → (∀ n, Meets H (Q n)) →
        (∀ n, Meets (evenPart H) (D n)) ∧
        (∀ n, Meets (insertSet (evenPart H) (oddPart H)) (D n)) ∧
        (∀ n, Meets (insertSet (evenPart H)ᶜ (oddPart H)) (D n)) ∧
        (oddMask (setReal (oddPart H))).Infinite ∧
        (RelativeCode.ofNat e).eval
          (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
            (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) =
          oracle (F0 (evenPart H)) := by
  obtain ⟨R, hR, e, p, E, hE, hsem⟩ :=
    exists_dense_insertionRecovery_program pi F0 D hd ho hDegree
  let a := composedInsertionLeftCode c
  let b := composedInsertionRightCode c (RelativeCode.ofNat e)
  have ha (H : Set ℕ) (hH : ∀ n, Meets (evenPart H) (D n)) :
      a.eval (oracle (setJoin P H)) = oracle (F0 (evenPart H)) :=
    eval_composedInsertionLeftCode c P H _ (hEval _ hH)
  have hb (H : Set ℕ)
      (hi : ∀ n, Meets (insertSet (evenPart H) (oddPart H)) (D n))
      (hj : ∀ n, Meets (insertSet (evenPart H)ᶜ (oddPart H)) (D n)) :
      b.eval (oracle (setJoin P H)) = (RelativeCode.ofNat e).eval
        (oracle (setJoin (F0 (insertSet (evenPart H) (oddPart H)))
          (F0 (insertSet (evenPart H)ᶜ (oddPart H))))) :=
    eval_composedInsertionRightCode c _ P H _ _ (hEval _ hi) (hEval _ hj)
  have hbe (H : Set ℕ) (hH : H ∈ E) :
      b.eval (oracle (setJoin P H)) = oracle (F0 (evenPart H)) := by
    obtain ⟨_, _, hi, hj, _, hr⟩ := hsem H hH
    exact (hb H hi hj).trans hr
  have hagree (H : Set ℕ) (hH : H ∈ E) :
      a.eval (oracle (setJoin P H)) = b.eval (oracle (setJoin P H)) :=
    (ha H (hsem H hH).2.1).trans (hbe H hH).symm
  let Q : ℕ → Set (List Bool) := fun n => R n ∩ (insertionRecoveryRequirements D n ∩ programTotalityRequirement P b p n)
  have hqd (n : ℕ) : Dense (Q n) := by
    intro s
    obtain ⟨t, hst, ht⟩ := (hR n).1 s
    have hbd := programTotalityRequirement_dense P b p E hE (by
      intro H hH k
      rw [hbe H hH]
      exact Part.some_dom _) n
    obtain ⟨v, htv, hv⟩ := insertionRecoveryRequirements_dense D hd ho n t
    obtain ⟨u, hvu, hu⟩ := hbd v
    have htu := htv.trans hvu
    exact ⟨u, hst.trans htu, (hR n).2 htu ht,
      insertionRecoveryRequirements_open D hd ho n hvu hv, hu⟩
  have hqo (n : ℕ) : Open (Q n) := by
    intro s t hst hs
    exact ⟨(hR n).2 hst hs.1, insertionRecoveryRequirements_open D hd ho n hst hs.2.1,
      programTotalityRequirement_open P b p n hst hs.2.2⟩
  refine ⟨e, p, Q, fun n => ⟨hqd n, hqo n⟩,
    exists_generic_extending p Q hqd hqo, ?_⟩
  intro H hp hH
  -- Repeat the explicit requirements since the selection interface hides R.
  have hsemR : ∀ n, Meets H (insertionRecoveryRequirements D n) := by
    intro n
    obtain ⟨k, hk⟩ := hH n
    exact ⟨k, hk.2.1⟩
  obtain ⟨hx, hi, hm⟩ := insertionRecoveryRequirements_semantics D H hsemR
  have hbt := program_total_of_meets P b p H hp (by
    intro n
    obtain ⟨k, hk⟩ := hH n
    exact ⟨k, hk.2.2⟩)
  have hat : ∀ n, (a.eval (oracle (setJoin P H)) n).Dom := by
    intro n
    rw [ha H hx]
    exact Part.some_dom _
  have heq := dense_program_agreement P a b E p hE hagree H hp hat hbt
  refine ⟨hx, hi _, hi _, hm, ?_⟩
  exact (hb H (hi _) (hi _)).symm.trans (heq.symm.trans (ha H hx))

end TuringJump.Coding
