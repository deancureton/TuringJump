module

public import TuringJump.Coding.DegreeFamilies.TowerArithmetic
public import TuringJump.Coding.OracleArithmetic.FamilyTerms

/-! A closed finite natural-number formula for the actual tower law, evaluated
in the common oracle R join (A join Z). No tower hypothesis is used to compile
or interpret the formula. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

/-- Substituting the lifted column oracle preserves every original program,
including partial and malformed indices, without a tower assumption. -/
theorem evalNat_commonTowerColumn (R A Z : Set ℕ) (i e : ℕ) :
    RelativeCode.evalNat (oracle (setJoin R (setJoin A Z)))
      (RelativeCode.substIndex2 (liftTowerIndex (towerColumnIndex i)) e) =
        RelativeCode.evalNat (oracle (column Z i)) e := by
  rw [RelativeCode.evalNat_substIndex2, evalNat_liftTowerIndex,
    evalNat_towerColumnIndex]

/-- The common-oracle verifier detects the original column's diagonal halting. -/
theorem towerColumn_jump_iff_commonVerifier (R A Z : Set ℕ) (i e : ℕ) :
    e ∈ setJump (column Z i) ↔
      ∃ fuel value, PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z)))
        PrimitiveCode.convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair
          (RelativeCode.substIndex2 (liftTowerIndex (towerColumnIndex i)) e) e)
          fuel) value) = 1 := by
  rw [← evalNat_dom_iff_primitive, evalNat_commonTowerColumn]
  rfl

namespace OracleArithmetic

/-- Actual even and odd query offsets in a characteristic join. -/
noncomputable def evenQuery (t : ProgramTerm α) : ProgramTerm α :=
  unaryTerm RelativeCode.primrec_joinEven t

noncomputable def oddQuery (t : ProgramTerm α) : ProgramTerm α :=
  unaryTerm RelativeCode.primrec_joinOdd t

/-- A query to the input A inside R join (A join Z). -/
noncomputable def inputBitTerm (t : ProgramTerm α) : ProgramTerm α :=
  .oracle (oddQuery (evenQuery t))

/-- A query to the tower Z inside R join (A join Z). -/
noncomputable def towerBitTerm (t : ProgramTerm α) : ProgramTerm α :=
  .oracle (oddQuery (oddQuery t))

@[simp] theorem eval_inputBitTerm (R A Z : Set ℕ) (v : α → ℕ) (t : ProgramTerm α) :
    (inputBitTerm t).eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v =
        characteristic A (t.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
          (characteristic (setJoin R (setJoin A Z))) v) := by
  simp [inputBitTerm, oddQuery, evenQuery, Term.eval]

@[simp] theorem eval_towerBitTerm (R A Z : Set ℕ) (v : α → ℕ) (t : ProgramTerm α) :
    (towerBitTerm t).eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v =
        characteristic Z (t.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
          (characteristic (setJoin R (setJoin A Z))) v) := by
  simp [towerBitTerm, oddQuery, Term.eval]

/-- The program index is a numeric term, not a varying program symbol. -/
noncomputable def towerDiagonalIndexTerm (i e : ProgramTerm α) : ProgramTerm α :=
  substituteTerm (towerIndexTerm (unaryTerm primrec_towerColumnIndex i)) e

@[simp] theorem eval_towerDiagonalIndexTerm (B : Set ℕ) (v : α → ℕ)
    (i e : ProgramTerm α) :
    (towerDiagonalIndexTerm i e).eval (PrimitiveCode.eval (characteristic B))
      (characteristic B) v = RelativeCode.substIndex2
        (liftTowerIndex (towerColumnIndex
          (i.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v)))
        (e.eval (PrimitiveCode.eval (characteristic B)) (characteristic B) v) := by
  simp only [towerDiagonalIndexTerm, substituteTerm, towerIndexTerm,
    eval_binaryTerm, eval_unaryTerm]

/-- Two actual natural binders supply the verifier's finite fuel and output. -/
noncomputable def towerHaltsFormula (i e : ProgramTerm α) : ProgramFormula α :=
  Formula.ex (Formula.ex (.equal
    (.program PrimitiveCode.convergenceCheckCode
      (.pair (.pair (.pair
        (towerDiagonalIndexTerm ((i.rename some).rename some) ((e.rename some).rename some))
        ((e.rename some).rename some)) (.var (some none))) (.var none))) one))

theorem eval_towerHaltsFormula (R A Z : Set ℕ) (v : α → ℕ) (i e : ProgramTerm α) :
    (towerHaltsFormula i e).eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
      e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v ∈
      setJump (column Z (i.eval
        (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)) := by
  simp only [towerHaltsFormula, Formula.eval_ex, Formula.eval, Term.eval, one,
    eval_towerDiagonalIndexTerm, Term.eval_rename]
  simpa only [Function.comp_def, Formula.extend, Option.elim_some, Option.elim_none]
    using (towerColumn_jump_iff_commonVerifier R A Z
      (i.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)
      (e.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
        (characteristic (setJoin R (setJoin A Z))) v)).symm

/-- Literal column-zero equality, universally quantified over its argument. -/
noncomputable def towerZeroFormula : ProgramFormula Empty :=
  .all (.equal (towerBitTerm (.pair .zero (.var none))) (inputBitTerm (.var none)))

/-- Literal successor-column equivalence, universally quantified over level
and diagonal program. The existential fuel/output binders are inside halting. -/
noncomputable def towerStepFormula : ProgramFormula Empty :=
  .all (.all (Formula.conj
    (.imp (.equal (towerBitTerm (.pair (.succ (.var (some none))) (.var none))) one)
      (towerHaltsFormula (.var (some none)) (.var none)))
    (.imp (towerHaltsFormula (.var (some none)) (.var none))
      (.equal (towerBitTerm (.pair (.succ (.var (some none))) (.var none))) one))))

/-- A fixed, closed finite syntax tree recognizing exactly the actual tower law. -/
noncomputable def towerFormula : ProgramFormula Empty :=
  Formula.conj towerZeroFormula towerStepFormula

theorem eval_towerZeroFormula (R A Z : Set ℕ) (v : Empty → ℕ) :
    towerZeroFormula.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔ column Z 0 = A := by
  simp only [towerZeroFormula, Formula.eval, eval_towerBitTerm, eval_inputBitTerm,
    Term.eval, Formula.extend, Option.elim_none]
  constructor
  · intro h
    apply Set.ext
    intro n
    exact (characteristic_eq_one_iff (column Z 0) n).symm.trans
      ((congrArg (fun k => k = 1) (h n)).to_iff.trans (characteristic_eq_one_iff A n))
  · intro h n
    change characteristic (column Z 0) n = characteristic A n
    rw [h]

theorem eval_towerStepFormula (R A Z : Set ℕ) (v : Empty → ℕ) :
    towerStepFormula.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔
      ∀ i, column Z (i + 1) = setJump (column Z i) := by
  simp only [towerStepFormula, Formula.eval, Formula.eval_conj, eval_towerBitTerm,
    eval_towerHaltsFormula, Term.eval, one, Formula.extend,
    Option.elim_some, Option.elim_none, characteristic_eq_one_iff]
  constructor
  · intro h i
    exact Set.ext (fun e => ⟨(h i e).1, (h i e).2⟩)
  · intro h i e
    have hi := Iff.of_eq (congrArg (fun X : Set ℕ => e ∈ X) (h i))
    exact ⟨hi.mp, hi.mpr⟩

/-- Exact semantics for arbitrary R,A,Z; in particular no tower is assumed. -/
theorem eval_towerFormula (R A Z : Set ℕ) (v : Empty → ℕ) :
    towerFormula.eval (PrimitiveCode.eval (characteristic (setJoin R (setJoin A Z))))
      (characteristic (setJoin R (setJoin A Z))) v ↔ IsJumpTower A Z := by
  rw [towerFormula, Formula.eval_conj, eval_towerZeroFormula, eval_towerStepFormula]
  rfl

end OracleArithmetic
end TuringJump.Coding
