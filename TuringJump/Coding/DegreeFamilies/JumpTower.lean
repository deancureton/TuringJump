module

public import TuringJump.Coding.Index.OrderDecision
public import TuringJump.Coding.DegreeFamilies.Presentation

/-! The actual full finite-jump tower, coded by one real. Its recursive column
law uniquely determines this real and gives one uniform oracle for all levels. -/

@[expose] public section

namespace TuringJump.Coding

/-- One constructed real containing every actual finite jump of A. -/
def omegaJumpOracle (A : Set ℕ) : Set ℕ :=
  countableJoin (fun n => jumpOracle n A)

/-- The exact recursive law, without an assumed existence witness. -/
def IsJumpTower (A Z : Set ℕ) : Prop :=
  column Z 0 = A ∧
    ∀ n, column Z (n + 1) = setJump (column Z n)

@[simp] theorem column_omegaJumpOracle (A : Set ℕ) (n : ℕ) :
    column (omegaJumpOracle A) n = jumpOracle n A := by
  ext k
  exact mem_countableJoin_pair (fun n => jumpOracle n A) n k

/-- The constructed real realizes the exact tower law for every original A. -/
theorem isJumpTower_omegaJumpOracle (A : Set ℕ) :
    IsJumpTower A (omegaJumpOracle A) := by
  constructor
  · rw [column_omegaJumpOracle]; rfl
  · intro n
    simp only [column_omegaJumpOracle, jumpOracle]

/-- Every column of any tower is the original actual finite jump. -/
theorem IsJumpTower.column_eq {A Z : Set ℕ} (h : IsJumpTower A Z) (n : ℕ) :
    column Z n = jumpOracle n A := by
  induction n with
  | zero => exact h.1
  | succ n ih => rw [h.2 n, ih]; rfl

/-- Pairing exhausts the real, so the recursive column law gives uniqueness. -/
theorem IsJumpTower.eq_omegaJumpOracle {A Z : Set ℕ} (h : IsJumpTower A Z) :
    Z = omegaJumpOracle A := by
  ext k
  have hc := congrArg (fun S : Set ℕ => k.unpair.2 ∈ S) (h.column_eq k.unpair.1)
  simpa only [column, Set.mem_ofPred_eq, Nat.pair_unpair, omegaJumpOracle,
    countableJoin] using (Iff.of_eq hc)


/-- Each actual finite level reduces to the single tower oracle. -/
theorem IsJumpTower.setReducible {A Z : Set ℕ} (h : IsJumpTower A Z) (n : ℕ) :
    SetReducible (jumpOracle n A) Z := by
  rw [h.eq_omegaJumpOracle]
  exact setReducible_countableJoin (fun n => jumpOracle n A) n


/-- Transport a whole computation, including a joint family computation, intact. -/
theorem IsJumpTower.computableIn_of_finiteJump
    {α σ : Type*} [Primcodable α] [Primcodable σ]
    {A Z : Set ℕ} (h : IsJumpTower A Z) {r : ℕ} {f : α → σ}
    (hf : ComputableIn {oracle (jumpOracle r A)} f) :
    ComputableIn {oracle Z} f :=
  computableIn_of_setReducible (h.setReducible r) hf

end TuringJump.Coding
