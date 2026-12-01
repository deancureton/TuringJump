module

public import TuringJump.Coding.OracleStandard.Translation

/-! Pack universal real witnesses into one real while keeping the original
parameter real separate. All translated formulas retain literal arithmetic syntax. -/
@[expose] public section
namespace TuringJump.Coding.OracleArithmetic.Standard

/-- Read the original common oracle R⊕(A⊕Z) using parameter R and the odd
part of the single universal real. The even part stores the auxiliary graph. -/
def commonMembershipFormula (t : Term α) : Formula α :=
  Formula.ex (Formula.disj
    (Formula.conj (.equal (t.rename some) (.mul (Term.numeral 2) (.var none))) (.setB (.var none)))
    (Formula.conj (.equal (t.rename some) (.succ (.mul (Term.numeral 2) (.var none))))
      (.setS (t.rename some))))

@[simp] theorem eval_commonMembershipFormula (t : Term α) (W R : Set ℕ) (v : α → ℕ) :
    (commonMembershipFormula t).eval W R v ↔ t.eval v ∈ setJoin R (oddPart W) := by
  simp only [commonMembershipFormula,Formula.eval_ex,Formula.eval_disj,Formula.eval_conj,
    Formula.eval,Term.eval_rename,Term.eval,Term.eval_numeral,Formula.extend,
    Function.comp_def,Option.elim_none,Option.elim_some]
  generalize t.eval v = n
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k,rfl⟩ := he
    have hm : (k+k ∈ setJoin R (oddPart W)) ↔ k ∈ R := by
      rw [← Nat.two_mul]
      change (Nat.bit false k ∈ setJoin R (oddPart W)) ↔ k ∈ R
      simp [setJoin]
    rw [hm]
    constructor
    · rintro ⟨m,⟨he,hr⟩ | ⟨ho,hw⟩⟩
      · have : m = k := by omega
        simpa [this] using hr
      · omega
    · intro hk
      exact ⟨k,Or.inl ⟨by omega,hk⟩⟩
  · obtain ⟨k,rfl⟩ := ho
    have hm : (2*k+1 ∈ setJoin R (oddPart W)) ↔ 2*k+1 ∈ W := by
      change (Nat.bit true k ∈ setJoin R (oddPart W)) ↔ 2*k+1 ∈ W
      simp [setJoin,oddPart]
    rw [hm]
    constructor
    · rintro ⟨m,⟨he,hr⟩ | ⟨ho,hw⟩⟩
      · omega
      · exact hw
    · intro hk
      exact ⟨k,Or.inr ⟨rfl,hk⟩⟩

/-- No new symbol: only the two existing set predicates change interpretation. -/
def bundleFormula : Formula α → Formula α
  | .equal t u => .equal t u
  | .setS t => .setS (.mul (Term.numeral 2) t)
  | .setB t => commonMembershipFormula t
  | .falsum => .falsum
  | .imp φ ψ => .imp (bundleFormula φ) (bundleFormula ψ)
  | .all φ => .all (bundleFormula φ)

@[simp] theorem eval_bundleFormula (ψ : Formula α) (W R : Set ℕ) (v : α → ℕ) :
    (bundleFormula ψ).eval W R v ↔ ψ.eval (evenPart W) (setJoin R (oddPart W)) v := by
  induction ψ with
  | equal t u => rfl
  | setS t => simp [bundleFormula,Formula.eval,Term.eval,evenPart]
  | setB t => exact eval_commonMembershipFormula t W R v
  | falsum => rfl
  | imp φ ψ hφ hψ => exact imp_congr (hφ v) (hψ v)
  | all φ ih => exact forall_congr' (fun n => ih (Formula.extend n v))

theorem forall_three_reals_iff_bundle (ψ : Formula α) (R : Set ℕ) (v : α → ℕ) :
    (∀ S A Z : Set ℕ, ψ.eval S (setJoin R (setJoin A Z)) v) ↔
      ∀ W : Set ℕ, (bundleFormula ψ).eval W R v := by
  simp only [eval_bundleFormula]
  constructor
  · intro h W
    simpa only [setJoin_evenPart_oddPart] using h (evenPart W) (evenPart (oddPart W)) (oddPart (oddPart W))
  · intro h S A Z
    simpa only [evenPart_join,oddPart_join] using h (setJoin S (setJoin A Z))

end TuringJump.Coding.OracleArithmetic.Standard
