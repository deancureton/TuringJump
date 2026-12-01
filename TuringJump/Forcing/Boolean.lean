module

public import TuringJump.Forcing.AtomicTest

/-!
# Finite Boolean forcing

A Boolean body is concrete finite syntax over natural functional-code atoms.
Forcing means truth at every legal finite extension. Each finite valuation
has an actual permanent realization, by one longer-use stabilizing extension.
No generic filter or higher-level decision theorem is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Forcing

inductive BooleanFormula where
  | falsum
  | atom : ℕ → BooleanFormula
  | neg : BooleanFormula → BooleanFormula
  | conj : BooleanFormula → BooleanFormula → BooleanFormula
  deriving DecidableEq

namespace BooleanFormula

def eval (v : ℕ → Bool) : BooleanFormula → Bool
  | falsum => false
  | atom n => v n
  | neg φ => !(eval v φ)
  | conj φ ψ => eval v φ && eval v ψ

def support : BooleanFormula → Finset ℕ
  | falsum => ∅
  | atom n => {n}
  | neg φ => support φ
  | conj φ ψ => support φ ∪ support ψ

theorem eval_eq_of_eq_on_support {v w : ℕ → Bool} (φ : BooleanFormula)
    (h : ∀ n ∈ φ.support, v n = w n) : φ.eval v = φ.eval w := by
  induction φ with
  | falsum => rfl
  | atom n => exact h n (Finset.mem_singleton_self n)
  | neg φ ih => exact congrArg Bool.not (ih h)
  | conj φ ψ ihφ ihψ =>
    exact congrArg₂ (· && ·) (ihφ (fun n hn => h n (Finset.mem_union_left _ hn)))
      (ihψ (fun n hn => h n (Finset.mem_union_right _ hn)))

/-- A genuine finite bound on every valid atom's oracle use. -/
def useBound (φ : BooleanFormula) : ℕ := φ.support.sup atomicPrefixBound

end BooleanFormula

/-- Natural-code membership in the finite functional, excluding noncanonical aliases. -/
noncomputable def FiniteFunctional.codeValue (F : FiniteFunctional) (n : ℕ) : Bool := by
  classical
  exact decide (∃ a ∈ F.axioms, Encodable.encode a = n)

@[simp] theorem FiniteFunctional.codeValue_eq_true_iff (F : FiniteFunctional) (n : ℕ) :
    F.codeValue n = true ↔ ∃ a ∈ F.axioms, Encodable.encode a = n := by
  classical
  simp [FiniteFunctional.codeValue]

noncomputable def BooleanFormula.evalFinite (φ : BooleanFormula) (F : FiniteFunctional) : Bool :=
  φ.eval F.codeValue

/-- Exact finite-extension semantics; its effective finite reduction is proved separately. -/
def ForcesBoolean (p : Condition) (φ : BooleanFormula) : Prop :=
  ∀ q ≤ p, φ.evalFinite q.functional = true

namespace Condition

/-- Every finite Boolean valuation is realized permanently by an actual extension. -/
theorem exists_stable_boolean_valuation (p : Condition) (φ : BooleanFormula) :
    ∃ q ≤ p, ∀ r ≤ q, φ.evalFinite r.functional = φ.evalFinite p.functional := by
  obtain ⟨q, hqp, hstable⟩ := p.exists_stabilizing_extension φ.useBound
  refine ⟨q, hqp, fun r hr => ?_⟩
  apply BooleanFormula.eval_eq_of_eq_on_support
  intro n hn
  have hcodes : (∃ a ∈ r.functional.axioms, Encodable.encode a = n) ↔
      ∃ a ∈ p.functional.axioms, Encodable.encode a = n := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hb : a.use.length ≤ φ.useBound := by
        simpa only [BooleanFormula.useBound, atomicPrefixBound_encode] using Finset.le_sup (f := atomicPrefixBound) hn
      exact ⟨a, (hstable r hr a hb).mp ha, rfl⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, hr.inclusion (hqp.inclusion ha), he⟩
  classical
  simp only [FiniteFunctional.codeValue, hcodes]

/-- Bounded decisions are dense by explicit finite extensions, not an axiom. -/
theorem exists_boolean_decision (p : Condition) (φ : BooleanFormula) :
    ∃ q ≤ p, ForcesBoolean q φ ∨ ForcesBoolean q (.neg φ) := by
  obtain ⟨q, hqp, hs⟩ := p.exists_stable_boolean_valuation φ
  refine ⟨q, hqp, ?_⟩
  cases he : φ.evalFinite p.functional with
  | false =>
    right
    intro r hr
    simp only [BooleanFormula.evalFinite, BooleanFormula.eval]
    have hh := hs r hr
    rw [he] at hh
    exact congrArg Bool.not hh
  | true => exact Or.inl (fun r hr => (hs r hr).trans he)

end Condition

theorem ForcesBoolean.eval {p : Condition} {φ : BooleanFormula} (h : ForcesBoolean p φ) :
    φ.evalFinite p.functional = true := h p le_rfl

theorem ForcesBoolean.mono {p q : Condition} {φ : BooleanFormula}
    (h : ForcesBoolean p φ) (hqp : q ≤ p) : ForcesBoolean q φ :=
  fun r hr => h r (le_trans hr hqp)

/-- Negation has the source forcing meaning because every valuation can be frozen. -/
theorem forcesBoolean_neg_iff (p : Condition) (φ : BooleanFormula) :
    ForcesBoolean p (.neg φ) ↔ ∀ q ≤ p, ¬ ForcesBoolean q φ := by
  constructor
  · intro hn q hqp hq
    have hp := hn q hqp
    have htrue := hq.eval
    simp only [BooleanFormula.evalFinite, BooleanFormula.eval] at hp
    change Bool.not (φ.evalFinite q.functional) = true at hp
    rw [htrue] at hp
    contradiction
  · intro h q hqp
    obtain ⟨r, hrq, hs⟩ := q.exists_stable_boolean_valuation φ
    have hfalse : φ.evalFinite q.functional = false := by
      cases he : φ.evalFinite q.functional with
      | false => rfl
      | true => exact False.elim (h r (le_trans hrq hqp) (fun s hsr => (hs s hsr).trans he))
    change Bool.not (φ.evalFinite q.functional) = true
    simp [hfalse]

@[simp] theorem forcesBoolean_atom_iff (p : Condition) (n : ℕ) :
    ForcesBoolean p (.atom n) ↔ p.functional.codeValue n = true := by
  constructor
  · intro h
    exact h.eval
  · intro h q hqp
    obtain ⟨a, ha, he⟩ := (FiniteFunctional.codeValue_eq_true_iff _ _).mp h
    exact (FiniteFunctional.codeValue_eq_true_iff _ _).mpr ⟨a, hqp.inclusion ha, he⟩

@[simp] theorem forcesBoolean_conj_iff (p : Condition) (φ ψ : BooleanFormula) :
    ForcesBoolean p (.conj φ ψ) ↔ ForcesBoolean p φ ∧ ForcesBoolean p ψ := by
  constructor
  · intro h
    have hh : ∀ q ≤ p, φ.evalFinite q.functional = true ∧ ψ.evalFinite q.functional = true := by
      intro q hqp
      simpa [BooleanFormula.evalFinite, BooleanFormula.eval] using h q hqp
    exact ⟨fun q hqp => (hh q hqp).1, fun q hqp => (hh q hqp).2⟩
  · rintro ⟨hφ, hψ⟩ q hqp
    change (φ.evalFinite q.functional && ψ.evalFinite q.functional) = true
    simp [hφ q hqp, hψ q hqp]

@[simp] theorem not_forcesBoolean_falsum (p : Condition) : ¬ ForcesBoolean p .falsum := by
  intro h
  have hh := h.eval
  contradiction

end TuringJump.Forcing
