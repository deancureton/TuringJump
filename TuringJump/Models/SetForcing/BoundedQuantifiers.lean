module

public import TuringJump.Models.SetForcing.DirectCongruence
public import TuringJump.Models.Cohen.BoundedForcingSyntax

/-! The forcing clause for implication, expressed directly over stronger
conditions of an arbitrary set-coded preorder. -/

@[expose] public section
namespace TuringJump.Models.SetForcing
open CodedCohen (Formula)

variable {P : ZFSet} [Preorder (CodedCondition P)]

theorem forces_imp_iff_direct (S : Set ZFSet) {n : ℕ}
    (phi psi : Formula n) (v : Fin n → ZFSet) (p : CodedCondition P) :
    Forces S (Formula.imp phi psi) v p ↔
      ∀ q, q ≤ p → Forces S phi v q → Forces S psi v q := by
  classical
  constructor
  · intro h q hqp hphi
    by_contra hn
    obtain ⟨r,hrq,hr⟩ := exists_forces_neg_of_not S psi v q hn
    exact h r (hrq.trans hqp) ⟨forces_mono S phi v hrq hphi,hr⟩
  · intro h q hqp hh
    exact hh.2 q le_rfl (h q hqp hh.1)


end TuringJump.Models.SetForcing
