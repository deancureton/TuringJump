module

public import TuringJump.Coding.OracleArithmetic.PersistenceFormula
public import TuringJump.Coding.OracleArithmetic.TowerFormula
public import TuringJump.Coding.OracleArithmetic.RealBundle

/-! A fixed literal arithmetic matrix for persistence. Its only second-order
binder is one universal real; no model absoluteness is asserted here. -/
@[expose] public section
namespace TuringJump.Coding.OracleArithmetic

noncomputable def guardedExtensionFormula (u w : ProgramTerm α) : ProgramFormula α :=
  .imp (towerFormula.rename Empty.elim) (extensionCriterionFormula u w)

theorem eval_guardedExtensionFormula (R A Z : Set ℕ) (v : α → ℕ) (u w : ProgramTerm α)
    (hu : TotalBinary R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v))
    (hw : TotalBinary R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v)) :
    (guardedExtensionFormula u w).eval
      (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
    (IsJumpTower A Z → ClassicalDegree.JumpTowerExtensionCriterion
      (indexedDegreeFamily R (u.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v))
      (indexedDegreeFamily R (w.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)) A Z) := by
  simp only [guardedExtensionFormula,Formula.eval,Formula.eval_rename]
  rw [eval_towerFormula]
  apply imp_congr_right
  intro hTower
  exact eval_extensionCriterionFormula R A Z hTower v u w hu hw

/-- The fixed finite matrix has only equality, zero, successor, addition,
multiplication, two unary set predicates and natural-number quantifiers.
Its first set predicate is universally quantified; the second is parameter R. -/
noncomputable def persistenceMatrix : Standard.Formula (Fin 2) :=
  Standard.bundleFormula (Standard.primitiveFormulaGraphMatrix
    (guardedExtensionFormula (.var 0) (.var 1)))

theorem eval_persistenceMatrix (R : Set ℕ) (v : Fin 2 → ℕ)
    (hu : TotalBinary R (v 0)) (hw : TotalBinary R (v 1)) :
    (∀ W : Set ℕ, persistenceMatrix.eval W R v) ↔
      ∀ A Z : Set ℕ, IsJumpTower A Z →
        ClassicalDegree.JumpTowerExtensionCriterion
          (indexedDegreeFamily R (v 0)) (indexedDegreeFamily R (v 1)) A Z := by
  rw [persistenceMatrix,← Standard.forall_three_reals_iff_bundle]
  constructor
  · intro h A Z
    have he : (guardedExtensionFormula (.var 0) (.var 1)).eval
        (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v :=
      (Standard.eval_iff_forall_primitiveFormulaGraphMatrix _ _ _).mpr (fun S => h S A Z)
    exact (eval_guardedExtensionFormula R A Z v (.var 0) (.var 1) hu hw).mp he
  · intro h S A Z
    apply (Standard.eval_iff_forall_primitiveFormulaGraphMatrix _ _ _).mp _ S
    exact (eval_guardedExtensionFormula R A Z v (.var 0) (.var 1) hu hw).mpr (h A Z)

end Coding.OracleArithmetic

namespace ClassicalDegree
open Coding Coding.OracleArithmetic

/-- Exact literal Π¹₁ recognition of the original automorphism's persistence, for any actual
total-binary presentation. No absoluteness or global extension is inferred merely from its
syntactic complexity. -/
theorem persistent_iff_literalPiOneOne
    {I : Order.Ideal ClassicalDegree} (hI : (I : Set ClassicalDegree).Countable)
    (rho : I ≃o I) (hz : jump ⊥ ∈ I) (R : Set ℕ) (v : Fin 2 → ℕ)
    (hu : TotalBinary R (v 0)) (hw : TotalBinary R (v 1))
    (hU : Set.range (fun n => ofSet (indexedDegreeFamily R (v 0) n)) = (I : Set ClassicalDegree))
    (hV : ∀ n (hn : ofSet (indexedDegreeFamily R (v 0) n) ∈ I),
      ofSet (indexedDegreeFamily R (v 1) n) =
        (rho ⟨ofSet (indexedDegreeFamily R (v 0) n),hn⟩).val) :
    Persistent rho ↔ ∀ W : Set ℕ, persistenceMatrix.eval W R v := by
  rw [eval_persistenceMatrix R v hu hw]
  exact persistent_iff_jumpTower_extensions hI rho hz _ _ hU hV


end ClassicalDegree
end TuringJump
