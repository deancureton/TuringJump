module

public import TuringJump.Coding.Standard.LowRecognition
public import TuringJump.Coding.Relations.SelectedUnary

/-! Standard arithmetic with any external predicate X has an actual finite unary code below X join
0-prime on the same fixed low standard domain. -/

@[expose] public section
namespace TuringJump.Coding.BoundedArithmetic

open ClassicalDegree OrderLanguage

/-- The intended x join 0-prime bound, with the classical empty oracle. -/
def parameterBound (X : Set ℕ) : ClassicalDegree := ofSet (setJoin X (setJump ∅))

theorem exists_predicate_parameters (X : Set ℕ) :
    ∃ p : RelationParams 1 → ClassicalDegree,
      (∀ j, p j ≤ parameterBound X) ∧ ∀ x : Fin 1 → ClassicalDegree,
      (relationFormula 1).Realize (Sum.elim x p) ↔
        ∃ k ∈ X, x 0 = LowArithmetic.degree k := by
  obtain ⟨p,hp,hr⟩ := exists_selected_unary_relation_parameters LowArithmetic.base
    LowArithmetic.representative X LowArithmetic.computableIn_representative_family
  have hlow : SetReducible (setJump LowArithmetic.base) (setJump ∅) := LowArithmetic.jump_base_le
  have hjoin : ofSet (setJoin X (setJump LowArithmetic.base)) ≤ parameterBound X :=
    setJoin_reducible (setReducible_setJoin_left _ _)
      (hlow.trans (setReducible_setJoin_right X (setJump ∅)))
  exact ⟨p,fun j => le_trans (hp j) hjoin,hr⟩

/-- Actual chosen finite parameters; the bound and satisfaction proof come from
the constructed selected antichain procedures, not from an assumed code. -/
noncomputable def predicateParameters (X : Set ℕ) : RelationParams 1 → ClassicalDegree :=
  (exists_predicate_parameters X).choose

theorem predicateParameters_le (X : Set ℕ) (j : RelationParams 1) :
    predicateParameters X j ≤ parameterBound X :=
  (exists_predicate_parameters X).choose_spec.1 j

theorem realize_predicate_global (X : Set ℕ) (x : Fin 1 → ClassicalDegree) :
    (relationFormula 1).Realize (Sum.elim x (predicateParameters X)) ↔
      ∃ k ∈ X, x 0 = LowArithmetic.degree k :=
  (exists_predicate_parameters X).choose_spec.2 x

theorem realize_predicate (X : Set ℕ) (n : ℕ) :
    (relationFormula 1).Realize (Sum.elim (fun _ : Fin 1 => LowArithmetic.degree n) (predicateParameters X)) ↔
      n ∈ X := by
  rw [realize_predicate_global]
  simp only [LowArithmetic.degree_injective.eq_iff]
  simp

theorem firstJump_le (X : Set ℕ) : jump (ofSet (∅ : Set ℕ)) ≤ parameterBound X :=
  setReducible_setJoin_right X (setJump ∅)

theorem domainParameters_le (X : Set ℕ) (j : RelationParams 1) :
    LowArithmetic.domainParameters j ≤ parameterBound X :=
  le_trans (LowArithmetic.domainParameters_le j) (firstJump_le X)


theorem successorParameters_le (X : Set ℕ) (j : RelationParams 2) :
    LowArithmetic.successorParameters j ≤ parameterBound X :=
  le_trans (LowArithmetic.successorParameters_le j) (firstJump_le X)


theorem degree_le (X : Set ℕ) (n : ℕ) : LowArithmetic.degree n ≤ parameterBound X :=
  le_trans (LowArithmetic.degree_le_firstJump n) (firstJump_le X)


end TuringJump.Coding.BoundedArithmetic
