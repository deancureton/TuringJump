module

public import TuringJump.Coding.Generic.ClockTransport
public import TuringJump.Coding.GenericPrograms.DoubleJumpLowerBound
public import TuringJump.Coding.Generic.ConeBound

/-! Source 6.2.7's jump-value comparison from two explicit representation
programs. The programs for an arbitrary automorphism and its inverse are not
constructed here. Every subsequent generic and reduction is constructed. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric

/-- Transport an actual generic into the inverse lower-bound family, then
remove its oracle. Both original generic-input programs remain explicit. -/
theorem generic_program_secondJump_image_reducible
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (P P' : Set ℕ) (c c' : RelativeCode) (F F' : Set ℕ → Set ℕ)
    (D D' : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hd' : ∀ n, Dense (D' n)) (ho' : ∀ n, Open (D' n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F Y) = pi (ofSet Y))
    (hEval' : ∀ Y, (∀ n, Meets Y (D' n)) → c'.eval (oracle (setJoin P' Y)) = oracle (F' Y))
    (hDegree' : ∀ Y, (∀ n, Meets Y (D' n)) → ofSet (F' Y) = pi.symm (ofSet Y))
    (Z W : Set ℕ) (hW : ofSet W = pi (ofSet Z)) :
    SetReducible (setJump (setJump W)) (setJump (setJump Z)) := by
  obtain ⟨Q,hQ,_,hlower⟩ := exists_generic_program_doubleJump_lower_bound
    pi.symm P' W c' F' D' hd' ho' hEval' hDegree'
  obtain ⟨T,hT⟩ := exists_generic_clock_transport pi P c F D hd ho hEval hDegree
  obtain ⟨E,hE,_,htransport⟩ := hT Q (fun n => (hQ n).1) (fun n => (hQ n).2)
  let R := fun n => E n ∩ arithmeticRequirement Z n
  have hRd (n : ℕ) : Dense (R n) := by
    intro w
    obtain ⟨v,hw,hv⟩ := (hE n).1 w
    obtain ⟨u,hvu,hu⟩ := wordDecision_dense
      (programDomain (jumpOracle n.unpair.1 Z) n.unpair.2) v
    exact ⟨u,hw.trans hvu,(hE n).2 hvu hv,hu⟩
  have hRo (n : ℕ) : Open (R n) := by
    intro w v hwv hw
    exact ⟨(hE n).2 hwv hw.1,wordDecision_open _ hwv hw.2⟩
  apply setReducible_of_all_generic_joins (setJump (setJump W)) (setJump (setJump Z)) R hRd hRo
  intro G hG
  have hEG : ∀ n, Meets G (E n) := fun n => by
    obtain ⟨k,hk⟩ := hG n
    exact ⟨k,hk.1⟩
  have hAG : ArithmeticallyCohenGeneric Z G := arithmeticGeneric_of_meets Z G (fun n => by
    obtain ⟨k,hk⟩ := hG n
    exact ⟨k,hk.2⟩)
  obtain ⟨_,hTG,hbound⟩ := htransport G hEG
  obtain ⟨Y,hY⟩ : ∃ Y : Set ℕ, ofSet Y = pi (ofSet G) := Quotient.exists_rep _
  have hTY : ofSet (T G) ≤ pi (ofSet G) := by
    rw [← hY]
    exact (ofSet_le_iff _ _).mpr (hbound Y hY)
  obtain ⟨V,hV⟩ : ∃ V : Set ℕ,
      ofSet V = pi.symm (ofSet (setJoin W (T G))) := Quotient.exists_rep _
  have hVZG : SetReducible V (setJoin Z G) := by
    apply (ofSet_le_iff _ _).mp
    change ofSet V ≤ ofSet Z ⊔ ofSet G
    calc
      ofSet V = pi.symm (ofSet W ⊔ ofSet (T G)) := hV
      _ ≤ pi.symm (pi (ofSet Z) ⊔ pi (ofSet G)) :=
        pi.symm.monotone (sup_le_sup (le_of_eq hW) hTY)
      _ = ofSet Z ⊔ ofSet G := by rw [← pi.map_sup,pi.symm_apply_apply]
  have hJ := (hlower (T G) hTG V hV).trans (setReducible_jumpOracle hVZG 2)
  exact hJ.trans hAG.doubleJump_join_equivalent.1

/-- Applying the constructed comparison to both supplied programs gives the
same second jump for a set and every representative of its image degree. -/
theorem generic_program_secondJump_image_equivalent
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (P P' : Set ℕ) (c c' : RelativeCode) (F F' : Set ℕ → Set ℕ)
    (D D' : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hd' : ∀ n, Dense (D' n)) (ho' : ∀ n, Open (D' n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F Y) = pi (ofSet Y))
    (hEval' : ∀ Y, (∀ n, Meets Y (D' n)) → c'.eval (oracle (setJoin P' Y)) = oracle (F' Y))
    (hDegree' : ∀ Y, (∀ n, Meets Y (D' n)) → ofSet (F' Y) = pi.symm (ofSet Y))
    (Z W : Set ℕ) (hW : ofSet W = pi (ofSet Z)) :
    SetEquivalent (setJump (setJump W)) (setJump (setJump Z)) := by
  refine ⟨generic_program_secondJump_image_reducible pi P P' c c' F F' D D'
    hd ho hd' ho' hEval hDegree hEval' hDegree' Z W hW,?_⟩
  apply generic_program_secondJump_image_reducible pi.symm P' P c' c F' F D' D
    hd' ho' hd ho hEval' hDegree' hEval hDegree W Z
  rw [hW,pi.symm_apply_apply]

/-- Degree-level source 6.2.7(1), conditional on the two displayed original
programs, with no additional genericity or lower-bound hypotheses. -/
theorem generic_program_doubleJump_eq
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (P P' : Set ℕ) (c c' : RelativeCode) (F F' : Set ℕ → Set ℕ)
    (D D' : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hd' : ∀ n, Dense (D' n)) (ho' : ∀ n, Open (D' n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F Y) = pi (ofSet Y))
    (hEval' : ∀ Y, (∀ n, Meets Y (D' n)) → c'.eval (oracle (setJoin P' Y)) = oracle (F' Y))
    (hDegree' : ∀ Y, (∀ n, Meets Y (D' n)) → ofSet (F' Y) = pi.symm (ofSet Y))
    (a : ClassicalDegree) : jump (jump (pi a)) = jump (jump a) := by
  obtain ⟨Z,hZ⟩ : ∃ Z : Set ℕ, ofSet Z = a := Quotient.exists_rep _
  obtain ⟨W,hW⟩ : ∃ W : Set ℕ, ofSet W = pi (ofSet Z) := Quotient.exists_rep _
  have he := generic_program_secondJump_image_equivalent pi P P' c c' F F' D D'
    hd ho hd' ho' hEval hDegree hEval' hDegree' Z W hW
  have he' := (ofSet_eq_iff _ _).mpr he
  change jump (jump (ofSet W)) = jump (jump (ofSet Z)) at he'
  simpa only [hW,hZ] using he'

/-- Realize the cone bounds and graph invariance from the original two
programs. In particular the global bounds needed by generic insertion are
proved here, rather than added as assumptions. -/
theorem generic_program_cone_and_doubleJump_invariance
    (pi : ClassicalDegree ≃o ClassicalDegree)
    (P P' : Set ℕ) (c c' : RelativeCode) (F F' : Set ℕ → Set ℕ)
    (D D' : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hd' : ∀ n, Dense (D' n)) (ho' : ∀ n, Open (D' n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F Y) = pi (ofSet Y))
    (hEval' : ∀ Y, (∀ n, Meets Y (D' n)) → c'.eval (oracle (setJoin P' Y)) = oracle (F' Y))
    (hDegree' : ∀ Y, (∀ n, Meets Y (D' n)) → ofSet (F' Y) = pi.symm (ofSet Y)) :
    (∀ a, pi a ≤ a ⊔ jump (jump ⊥)) ∧
    (∀ a, jump (jump ⊥) ≤ a → pi a = a) ∧
    (∀ a, pi (jump (jump a)) = jump (jump (pi a))) ∧
    ∀ a b, pi b = jump (jump (pi a)) ↔ b = jump (jump a) := by
  have heq := generic_program_doubleJump_eq pi P P' c c' F F' D D'
    hd ho hd' ho' hEval hDegree hEval' hDegree'
  have heq' := generic_program_doubleJump_eq pi.symm P' P c' c F' F D' D
    hd' ho' hd ho hEval' hDegree' hEval hDegree
  have hbound (a : ClassicalDegree) : pi a ≤ jump (jump a) := by
    calc
      pi a ≤ jump (jump (pi a)) := (le_jump _).trans (le_jump _)
      _ = jump (jump a) := heq a
  have hinv (a : ClassicalDegree) : pi.symm a ≤ jump (jump a) := by
    calc
      pi.symm a ≤ jump (jump (pi.symm a)) := (le_jump _).trans (le_jump _)
      _ = jump (jump a) := heq' a
  have hfix := fixed_above_doubleJump_bot_of_bounds pi hbound hinv
  have hcomm (a : ClassicalDegree) : pi (jump (jump a)) = jump (jump (pi a)) :=
    (hfix _ (jump_mono (jump_mono bot_le))).trans (heq a).symm
  refine ⟨cone_bound_of_doubleJump_bound pi hbound,hfix,hcomm,?_⟩
  intro a b
  rw [← hcomm a]
  exact pi.injective.eq_iff

end TuringJump.Coding
