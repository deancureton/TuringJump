module

public import TuringJump.Coding.Membership.Syntax
public import Mathlib.ModelTheory.Order

/-! # Translating actual first-order membership formulas

The order language is used solely as a one-binary-relation language. Its relation
may be interpreted by any relation on naturals; no order axioms are required.
-/

@[expose] public section
open FirstOrder FirstOrder.Language
namespace TuringJump.Coding.MembershipSyntax

variable {α : Type*}

/-- Terms in the function-free language are variables. -/
def termIndex (env : α → ℕ) : Language.order.Term α → ℕ
  | .var a => env a
  | .func f _ => nomatch f

/-- Mathlib binds the last finite index, whereas our syntax binds index zero. -/
def liftEnv {n : ℕ} (env : α ⊕ Fin n → ℕ) : α ⊕ Fin (n + 1) → ℕ :=
  Sum.elim (fun a => env (.inl a) + 1)
    (Fin.lastCases 0 (fun i => env (.inr i) + 1))

/-- Literal structural translation of every bounded first-order formula. -/
def ofBounded {n : ℕ} (env : α ⊕ Fin n → ℕ) :
    Language.order.BoundedFormula α n → MembershipSyntax
  | .falsum => .falsum
  | .equal t u => .equal (termIndex env t) (termIndex env u)
  | .rel .le ts => .member (termIndex env (ts 0)) (termIndex env (ts 1))
  | .imp p q => .imp (ofBounded env p) (ofBounded env q)
  | .all p => .all (ofBounded (liftEnv env) p)

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem realize_termIndex [Language.order.Structure ℕ]
    (env : α → ℕ) (theta : ℕ → ℕ) (t : Language.order.Term α) :
    theta (termIndex env t) = t.realize (fun a => theta (env a)) := by
  cases t with
  | var a => rfl
  | func f _ => exact nomatch f

set_option linter.concreteInstances false in
/-- Exact semantics for every valuation, including under quantifiers. -/
theorem evaluate_ofBounded [Language.order.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := Language.order) orderRel.le a ↔ R (a 0) (a 1))
    {n : ℕ} (env : α ⊕ Fin n → ℕ) (phi : Language.order.BoundedFormula α n)
    (theta : ℕ → ℕ) :
    evaluate R (ofBounded env phi) theta ↔
      phi.Realize (fun a => theta (env (.inl a))) (fun i => theta (env (.inr i))) := by
  induction phi generalizing theta with
  | falsum => rfl
  | equal t u =>
    simp only [ofBounded, evaluate, BoundedFormula.Realize]
    rw [realize_termIndex env theta, realize_termIndex env theta]
    have he : (fun a => theta (env a)) = Sum.elim
        (fun a => theta (env (.inl a))) (fun i => theta (env (.inr i))) := by
      funext a; cases a <;> rfl
    rw [he]
  | rel r ts =>
    cases r
    simp only [ofBounded, evaluate, BoundedFormula.Realize, hR]
    rw [realize_termIndex env theta, realize_termIndex env theta]
    have he : (fun a => theta (env a)) = Sum.elim
        (fun a => theta (env (.inl a))) (fun i => theta (env (.inr i))) := by
      funext a; cases a <;> rfl
    rw [he]
  | imp p q hp hq =>
    exact imp_congr (hp env theta) (hq env theta)
  | all p hp =>
    simp only [ofBounded, evaluate, BoundedFormula.Realize]
    apply forall_congr'
    intro x
    rw [hp]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [liftEnv, shiftFin]
    · simp [liftEnv, shiftFin]


/-- A sentence has no free labels; its code needs no chosen default valuation. -/
def ofSentence (phi : Language.order.Sentence) : MembershipSyntax :=
  ofBounded (Sum.elim Empty.elim Fin.elim0) phi

set_option linter.concreteInstances false in
theorem evaluate_ofSentence [Language.order.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ,
      Structure.RelMap (L := Language.order) orderRel.le a ↔ R (a 0) (a 1))
    (phi : Language.order.Sentence) (theta : ℕ → ℕ) :
    evaluate R (ofSentence phi) theta ↔ phi.Realize ℕ := by
  unfold ofSentence
  rw [evaluate_ofBounded R hR]
  unfold Sentence.Realize Formula.Realize
  apply iff_of_eq
  congr 1 <;> exact Subsingleton.elim _ _

set_option linter.concreteInstances false in
/-- Exact encoded satisfaction for every list code, including invalid list encodings. -/
theorem sat_ofSentence [Language.order.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ,
      Structure.RelMap (L := Language.order) orderRel.le a ↔ R (a 0) (a 1))
    (phi : Language.order.Sentence) (l : ℕ) :
    Sat R (encode (ofSentence phi)) l ↔ phi.Realize ℕ := by
  rw [sat_encode]
  exact evaluate_ofSentence R hR phi (readCode l)

end TuringJump.Coding.MembershipSyntax
