module

public import TuringJump.Coding.Membership.TruthNumeric

/-! # Finite numeric syntax for all first-order separation and replacement -/

@[expose] public section
namespace TuringJump.OrderLanguage.NumericFormula

noncomputable def ex {ι υ ρ : Type} {n : ℕ} (φ : NumericFormula ι υ ρ (n+1)) :
    NumericFormula ι υ ρ n := (NumericFormula.all φ.neg).neg

@[simp] theorem realize_ex {ι υ ρ : Type} {n : ℕ} (F : ι → ℕ → ℕ)
    (U : υ → ℕ → Prop) (B : ρ → ℕ → ℕ → Prop)
    (φ : NumericFormula ι υ ρ (n+1)) (a : Fin n → ℕ) :
    Realize F U B φ.ex a ↔ ∃ x, Realize F U B φ (Fin.snoc a x) := by
  classical
  simp [ex,NumericFormula.Realize]

end TuringJump.OrderLanguage.NumericFormula

namespace TuringJump.Coding.MembershipSyntax
open OrderLanguage OrderLanguage.NumericFormula

def relationTerm {n : ℕ} (t u : TruthTerm n) : TruthFormula n := .binary 0 t u

/-- Valid formula, finite parameter list, original set; then separating set and element. -/
noncomputable def separationNumeric : TruthFormula 0 :=
  ((validTerm (.var (0 : Fin 3))).imp (NumericFormula.ex (.all
    ((relationTerm (.var (4 : Fin 5)) (.var 3)).bicond
      ((relationTerm (.var 4) (.var 2)).conj
        (satTerm (.var 0) (consTerm (.var 4) (.var 1)))))))).close

/-- The functional premise is literal existence and uniqueness on the original set. -/
noncomputable def replacementNumeric : TruthFormula 0 :=
  ((validTerm (.var (0 : Fin 3))).imp
    ((NumericFormula.all ((relationTerm (.var (3 : Fin 4)) (.var 2)).imp
      (NumericFormula.ex ((satTerm (.var (0 : Fin 5)) (consTerm (.var 3) (consTerm (.var 4) (.var 1)))).conj
        (NumericFormula.all ((satTerm (.var (0 : Fin 6)) (consTerm (.var 3) (consTerm (.var 5) (.var 1)))).imp
          (NumericFormula.equal (.var 5) (.var 4)))))))).imp
    (NumericFormula.ex (NumericFormula.all ((relationTerm (.var (4 : Fin 5)) (.var 3)).bicond
      (NumericFormula.ex ((relationTerm (.var (5 : Fin 6)) (.var 2)).conj
        (satTerm (.var 0) (consTerm (.var 5) (consTerm (.var 4) (.var 1))))))))))).close

theorem realize_separationNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      separationNumeric Fin.elim0 ↔
      ∀ n l x, V n → ∃ y, ∀ u, R u y ↔ R u x ∧ S n (consCode u l) := by
  simp only [separationNumeric,realize_close,realize_bicond,realize_conj,realize_ex,
    validTerm,satTerm,consTerm,NumericFormula.Realize,ComputationTerm.eval,
    truthOperations,truthPredicates,Nat.unpair_pair,Fin.isValue,ite_true,
    show (1 : Fin 2) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,ite_false]
  simp [Fin.forall_fin_succ_pi,Fin.forall_fin_zero_pi,relationTerm,NumericFormula.Realize,
    ComputationTerm.eval,truthPredicates,Fin.snoc,Fin.castPred,Fin.castLT]

theorem realize_replacementNumeric (V : ℕ → Prop) (R S : ℕ → ℕ → Prop) :
    NumericFormula.Realize truthOperations (fun _ => V) (truthPredicates R S)
      replacementNumeric Fin.elim0 ↔
      ∀ n l x, V n → (∀ u, R u x → ∃! v, S n (consCode u (consCode v l))) →
        ∃ y, ∀ v, R v y ↔ ∃ u, R u x ∧ S n (consCode u (consCode v l)) := by
  simp only [replacementNumeric,realize_close,realize_bicond,realize_conj,realize_ex,
    validTerm,satTerm,consTerm,NumericFormula.Realize,ComputationTerm.eval,
    truthOperations,truthPredicates,Nat.unpair_pair,Fin.isValue,ite_true,
    show (1 : Fin 2) ≠ 0 by decide,show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide,ite_false,ExistsUnique]
  simp [Fin.forall_fin_succ_pi,Fin.forall_fin_zero_pi,relationTerm,NumericFormula.Realize,
    ComputationTerm.eval,truthPredicates,Fin.snoc,Fin.castPred,Fin.castLT]

end TuringJump.Coding.MembershipSyntax
