module

public import TuringJump.Coding.Standard.LowArithmetic
public import TuringJump.OrderLanguage.ArithmeticFormula

/-! Actual bounded codes recognize the fixed low standard arithmetic domain. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.LowArithmetic

open OrderLanguage ClassicalDegree

theorem decoded_domain (x : ClassicalDegree) :
    decodedUnary domainParameters x ↔ ∃ n, degree n = x := by
  exact (realize_domain x).trans (by simp only [eq_comm])

/-- The equivalence is constructed from the actual domain range and injectivity. -/
noncomputable def lowDegreeEquiv : ℕ ≃ DecodedDomain domainParameters := by
  let f : ℕ → DecodedDomain domainParameters := fun n =>
    ⟨degree n, (decoded_domain _).mpr ⟨n,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro m n he
    exact degree_injective (congrArg Subtype.val he)
  · intro x
    obtain ⟨n,hn⟩ := (decoded_domain x.1).mp x.2
    exact ⟨n,Subtype.ext hn⟩


theorem decoded_successor (m n : ℕ) :
    decodedBinary successorParameters (degree m) (degree n) ↔ n = m+1 := by
  have he : (fun i : Fin 2 => if i=0 then degree m else degree n) =
      (fun i => degree (![m,n] i)) := by
    funext i; fin_cases i <;> rfl
  rw [decodedBinary,decodedRelation,he]
  exact realize_successor m n


end TuringJump.Coding.LowArithmetic
