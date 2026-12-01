module

public import TuringJump.Coding.Generic.RelativeRepresentation
public import TuringJump.Coding.Generic.SecondFactor
public import TuringJump.Coding.Automorphisms.DoubleJumpLowerBound

/-! An actual nonempty generic family for the double-jump lower bound, from an explicit
generic-input representation program. The initial representation program is a hypothesis. -/

@[expose] public section
namespace TuringJump.Coding
open ClassicalDegree Forcing BinaryGeneric CohenInsertion PerfectTree

/-- All countable generic requirements are realized. The generic-input
representation program is explicit in the hypotheses, not an assumed theorem
about arbitrary automorphisms. -/
theorem exists_generic_program_doubleJump_lower_bound
    (pi : ClassicalDegree ≃o ClassicalDegree) (P Z : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ Q : ℕ → Set (List Bool), (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      (∃ G : Set ℕ, ∀ n, Meets G (Q n)) ∧
      ∀ G : Set ℕ, (∀ n, Meets G (Q n)) →
        ∀ Y, ofSet Y = pi (ofSet (setJoin Z G)) →
          SetReducible (setJump (setJump Z)) (jumpOracle 2 Y) := by
  obtain ⟨R,hR,_,hrep⟩ := exists_generic_relative_representation pi P c F0 D hd ho hEval hDegree
  let Q := arithmeticSecondRequirements Z R
  have hqd := arithmeticSecondRequirements_dense Z R (fun n => (hR n).1)
  have hqo := arithmeticSecondRequirements_open Z R (fun n => (hR n).2)
  refine ⟨Q,fun n => ⟨hqd n,hqo n⟩,exists_generic Q hqd hqo,?_⟩
  intro G hG Y hY
  obtain ⟨hg,hsecond⟩ := arithmetic_and_secondFactor_of_meets Z R G hG
  obtain ⟨F,hinj,hcont,hF⟩ := hrep _ hsecond
  have hj : setJoin (evenPart G) (setJoin (evenPart (oddPart G))
      (setJoin (evenPart (oddPart (oddPart G)))
        (oddPart (oddPart (oddPart G))))) = G := by
    simp only [setJoin_evenPart_oddPart]
  have hquad : ArithmeticallyCohenGeneric Z
      (setJoin (evenPart G) (setJoin (evenPart (oddPart G))
        (setJoin (evenPart (oddPart (oddPart G)))
          (oddPart (oddPart (oddPart G)))))) := by rw [hj]; exact hg
  apply represented_doubleJump_lower_bound pi Z _ _ _ _ hquad F hinj hcont hF Y
  simpa only [hj] using hY

end TuringJump.Coding
