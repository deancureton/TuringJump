module

public import TuringJump.Coding.Insertion.ContinuousRepresentation
public import TuringJump.Coding.Insertion.InjectiveRepresentation
public import TuringJump.Coding.Insertion.UniversalRequirements
public import TuringJump.Coding.Binary.FactorRequirements
public import TuringJump.Coding.Arithmetic.ProductGeneric

/-! Construct all-input injective relative maps on an actual countable generic
family from an explicitly supplied generic-input representation program.
Existence of that initial program for arbitrary automorphisms remains open. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree Forcing BinaryGeneric CohenInsertion PerfectTree

/-- Source6.1.3/6.1.4 construction with all insertion/factor requirements
realized. The sole representation input is the explicit generic-input program. -/
theorem exists_generic_relative_representation
    (pi : ClassicalDegree ≃o ClassicalDegree) (P : Set ℕ) (c : RelativeCode)
    (F0 : Set ℕ → Set ℕ) (D : ℕ → Set (List Bool))
    (hd : ∀ n, Dense (D n)) (ho : ∀ n, Open (D n))
    (hEval : ∀ Y, (∀ n, Meets Y (D n)) → c.eval (oracle (setJoin P Y)) = oracle (F0 Y))
    (hDegree : ∀ Y, (∀ n, Meets Y (D n)) → ofSet (F0 Y) = pi (ofSet Y)) :
    ∃ Q : ℕ → Set (List Bool), (∀ n, Dense (Q n) ∧ Open (Q n)) ∧
      (∃ G : Set ℕ, ∀ n, Meets G (Q n)) ∧
      ∀ G : Set ℕ, (∀ n, Meets G (Q n)) →
        ∃ F : Set ℕ → Set ℕ, Function.Injective F ∧ WordContinuousOn Set.univ F ∧
          ∀ X, ofSet (F X) ⊔ pi (ofSet G) = pi (ofSet X ⊔ ofSet G) := by
  let U := universalInsertionRequirements D
  let Q : ℕ → Set (List Bool) := fun n =>
    bif n.bodd then arithmeticRequirement ∅ n.div2 else evenPullback (U n.div2)
  have hqd (n : ℕ) : Dense (Q n) := by
    dsimp [Q]
    cases n.bodd
    · exact evenPullback_dense (universalInsertionRequirements_dense D hd ho _)
    · exact wordDecision_dense _
  have hqo (n : ℕ) : Open (Q n) := by
    dsimp [Q]
    cases n.bodd
    · exact evenPullback_open (universalInsertionRequirements_open D hd ho _)
    · exact wordDecision_open _
  refine ⟨Q,fun n => ⟨hqd n,hqo n⟩,exists_generic Q hqd hqo,?_⟩
  intro G hG
  have harith : ArithmeticallyCohenGeneric ∅ G := arithmeticGeneric_of_meets ∅ G (by
    intro n
    simpa [Q] using hG (Nat.bit true n))
  let G₀ := evenPart G
  let R := oddPart G
  have hjoin : setJoin G₀ R = G := setJoin_evenPart_oddPart G
  have hfull : ArithmeticallyCohenGeneric ∅ (setJoin G₀ R) := by rw [hjoin]; exact harith
  have hR : ArithmeticallyCohenGeneric G₀ R :=
    hfull.join_right_relative.of_setReducible (setReducible_setJoin_right _ _)
  have hG₀ : CohenGeneric ∅ G₀ := (hfull 0).join_left
  have hU : ∀ n, Meets G₀ (U n) := by
    intro n
    apply meets_evenStream
    simpa [Q] using hG (Nat.bit false n)
  have hMeet := meets_insertSet_of_meets_universalInsertionRequirements D G₀ hU
  obtain ⟨J,hJ,hcont,hdeg⟩ := exists_insertionContinuousRepresentation pi P c F0 D G₀
    hEval hDegree hMeet (oddMask_infinite_of_generic hG₀)
  obtain ⟨F,hinj,hFcont,hFdeg⟩ := exists_injective_relative_representation pi G₀ R hR J hcont hdeg
  refine ⟨F,hinj,hFcont,?_⟩
  simpa only [hjoin] using hFdeg

end TuringJump.Coding
