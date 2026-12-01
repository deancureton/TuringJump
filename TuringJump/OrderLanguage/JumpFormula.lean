module

public import TuringJump.Degrees.OrderLanguage
public import TuringJump.Degrees.JumpCharacterization

/-!
# Jump syntax conditional on an explicit double-jump formula

Only the pure order language occurs in the syntax. The formula `δ` and its double-jump
interpretation are hypotheses.
-/

public section

namespace TuringJump.OrderLanguage

open FirstOrder FirstOrder.Language

/-- With free variables `x,z`, no degree above `x` joins `z` to its `δ` image. -/
def noJoinFormula (δ : Language.order.Formula (Fin 2)) :
    Language.order.Formula (Fin 2) :=
  ((Term.var (Sum.inl 0)).le (Term.var (Sum.inr 0)) |>.imp
    (((BoundedFormula.relabel (fun i : Fin 3 =>
        if i = 0 then Sum.inl 1 else if i = 1 then Sum.inr 0 else Sum.inr 1)
        joinFormula) ⊓
      (BoundedFormula.relabel (fun i : Fin 2 =>
        if i = 0 then Sum.inr 0 else Sum.inr 1) δ)).ex).not).all

/-- With free variables `x,y`, `y` is greatest among the no-join degrees for `x`. -/
def jumpFromDoubleJumpFormula (δ : Language.order.Formula (Fin 2)) :
    Language.order.Formula (Fin 2) :=
  noJoinFormula δ ⊓
    ((BoundedFormula.relabel (fun i : Fin 2 =>
        if i = 0 then Sum.inl 0 else Sum.inr 0) (noJoinFormula δ)).imp
      ((Term.var (Sum.inr 0)).le (Term.var (Sum.inl 1)))).all

variable {M : Type*} [PartialOrder M] [Language.order.Structure M]
  [Language.order.OrderedStructure M]

/-- Semantics without assuming any double-jump interpretation of `δ`. -/
theorem realize_noJoin (δ : Language.order.Formula (Fin 2)) (v : Fin 2 → M) :
    (noJoinFormula δ).Realize v ↔
      ∀ g, v 0 ≤ g → ¬ ∃ w,
        (v 1 ≤ w ∧ g ≤ w ∧ ∀ u, v 1 ≤ u → g ≤ u → w ≤ u) ∧
        δ.Realize (fun i => if i = 0 then g else w) := by
  have hempty (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  have hj (f : Fin 3 → M) : joinFormula.Realize f ↔
      f 0 ≤ f 2 ∧ f 1 ≤ f 2 ∧ ∀ u, f 0 ≤ u → f 1 ≤ u → f 2 ≤ u :=
    realize_joinFormula f
  simp only [Formula.Realize] at hj
  have hm (g w : M) (i : Fin 2) :
      Sum.elim v (fun j : Fin 2 => if j = 0 then g else w)
        (if i = 0 then Sum.inr 0 else Sum.inr 1) =
        (if i = 0 then g else w) := by
    split <;> simp_all
  unfold noJoinFormula
  simp [Formula.Realize, Fin.snoc,
    Function.comp_def, hempty, hj, hm]

/-- Greatest-element semantics for the assembled pure-order formula. -/
theorem realize_jumpFromDoubleJumpFormula (δ : Language.order.Formula (Fin 2))
    (v : Fin 2 → M) :
    (jumpFromDoubleJumpFormula δ).Realize v ↔
      (noJoinFormula δ).Realize v ∧
      ∀ z, (noJoinFormula δ).Realize (fun i => if i = 0 then v 0 else z) → z ≤ v 1 := by
  have hempty (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  unfold jumpFromDoubleJumpFormula
  simp [Formula.Realize, Fin.snoc,
    Function.comp_def, hempty, apply_ite]

end TuringJump.OrderLanguage

namespace TuringJump.ClassicalDegree

open FirstOrder FirstOrder.Language

/-- Conditional interpretation: the supplied formula must define the actual double jump. -/
theorem realize_noJoin_of_doubleJumpFormula
    (δ : Language.order.Formula (Fin 2))
    (hd : ∀ v : Fin 2 → ClassicalDegree,
      δ.Realize v ↔ v 1 = jump (jump (v 0))) (v : Fin 2 → ClassicalDegree) :
    (OrderLanguage.noJoinFormula δ).Realize v ↔
      ∀ g, v 0 ≤ g → v 1 ⊔ g ≠ jump (jump g) := by
  rw [OrderLanguage.realize_noJoin]
  have hj (a g w : ClassicalDegree) :
      (a ≤ w ∧ g ≤ w ∧ ∀ u, a ≤ u → g ≤ u → w ≤ u) ↔ w = a ⊔ g := by
    constructor
    · rintro ⟨ha, hg, hw⟩
      exact le_antisymm (hw _ le_sup_left le_sup_right) (sup_le ha hg)
    · rintro rfl
      exact ⟨le_sup_left, le_sup_right, fun _ ha hg => sup_le ha hg⟩
  simp [hd, hj]

/-- Conditional correctness on the intended degrees, assuming the stated interpretation of the
double-jump formula. This theorem does not construct or assert existence of a double-jump formula.
-/
theorem realize_jumpFromDoubleJumpFormula_of_doubleJumpFormula
    (δ : Language.order.Formula (Fin 2))
    (hd : ∀ v : Fin 2 → ClassicalDegree,
      δ.Realize v ↔ v 1 = jump (jump (v 0))) (v : Fin 2 → ClassicalDegree) :
    (OrderLanguage.jumpFromDoubleJumpFormula δ).Realize v ↔ v 1 = jump (v 0) := by
  rw [OrderLanguage.realize_jumpFromDoubleJumpFormula]
  simp only [realize_noJoin_of_doubleJumpFormula δ hd, ite_true]
  exact (jump_eq_iff_greatest_no_doubleJump_join (v 0) (v 1)).symm

end TuringJump.ClassicalDegree
