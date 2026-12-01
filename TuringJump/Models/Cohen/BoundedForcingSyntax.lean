module

public import TuringJump.Models.SetForcing.Congruence
public import TuringJump.Models.ForcingNames.RelabelEval
public import TuringJump.Models.Forcing.FormulaRenaming

/-! Implication and bounded universal quantification in the finite membership
syntax, with their realization lemmas. -/

@[expose] public section
namespace TuringJump.Models.CodedCohen

def Formula.imp {n : ℕ} (phi psi : Formula n) : Formula n :=
  .neg (.and phi (.neg psi))

def Formula.boundedAll {n : ℕ} (D : Fin n) (phi : Formula (n+1)) : Formula n :=
  .all (Formula.imp (.mem (Fin.last n) D.castSucc) phi)


theorem realize_imp (N : ZFSet) {n : ℕ} (phi psi : Formula n) (v : Fin n → ZFSet) :
    (Formula.imp phi psi).Realize N v ↔ (phi.Realize N v → psi.Realize N v) := by
  classical
  simp [Formula.imp,Formula.Realize]

theorem realize_boundedAll (N : ZFSet) {n : ℕ} (D : Fin n)
    (phi : Formula (n+1)) (v : Fin n → ZFSet) :
    (Formula.boundedAll D phi).Realize N v ↔
      ∀ x ∈ N, x ∈ v D → phi.Realize N (Fin.snoc v x) := by
  simp only [Formula.boundedAll,Formula.Realize,realize_imp,Fin.snoc_last,Fin.snoc_castSucc]


end TuringJump.Models.CodedCohen
