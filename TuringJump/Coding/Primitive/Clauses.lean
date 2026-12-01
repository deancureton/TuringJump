module

public import TuringJump.Coding.Primitive.Equations
public import TuringJump.OrderLanguage.ComputationEquations

/-! # Finite term clauses for actual primitive oracle programs

The syntax contains no evaluator or recursor: recursion is specified by two
universally quantified equations. Satisfaction is exactly the original equations.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace TuringJump.Coding.PrimitiveCode
open OrderLanguage

namespace ClauseSyntax

def rename {σ τ β : Type} (r : σ → τ) : ComputationTerm σ β → ComputationTerm τ β
  | .var b => .var b
  | .zero => .zero
  | .unary s t => .unary (r s) (rename r t)
  | .pair t u => .pair (rename r t) (rename r u)

@[simp] theorem eval_rename {σ τ β : Type} (r : σ → τ) (f : τ → ℕ → ℕ)
    (v : β → ℕ) (t : ComputationTerm σ β) :
    (rename r t).eval 0 f Nat.pair v = t.eval 0 (f ∘ r) Nat.pair v := by
  induction t <;> simp_all [rename, ComputationTerm.eval, Function.comp_def]

abbrev Clause (σ : Type) := Σ n : ℕ, ComputationTerm σ (Fin n) × ComputationTerm σ (Fin n)

def Holds {σ : Type} (f : σ → ℕ → ℕ) (q : Clause σ) : Prop :=
  ∀ v : Fin q.1 → ℕ, q.2.1.eval 0 f Nat.pair v = q.2.2.eval 0 f Nat.pair v

def map {σ τ : Type} (r : σ → τ) (q : Clause σ) : Clause τ :=
  ⟨q.1, rename r q.2.1, rename r q.2.2⟩

@[simp] theorem holds_map {σ τ : Type} (r : σ → τ) (f : τ → ℕ → ℕ)
    (q : Clause σ) : Holds f (map r q) ↔ Holds (f ∘ r) q := by
  simp [Holds, map]

def Satisfies {σ : Type} (f : σ → ℕ → ℕ) (qs : List (Clause σ)) : Prop :=
  ∀ q ∈ qs, Holds f q

@[simp] theorem satisfies_append {σ : Type} (f : σ → ℕ → ℕ)
    (xs ys : List (Clause σ)) :
    Satisfies f (xs ++ ys) ↔ Satisfies f xs ∧ Satisfies f ys := by
  simp [Satisfies, or_imp, forall_and]

@[simp] theorem satisfies_map {σ τ : Type} (r : σ → τ) (f : τ → ℕ → ℕ)
    (qs : List (Clause σ)) :
    Satisfies f (qs.map (map r)) ↔ Satisfies (f ∘ r) qs := by
  induction qs with
  | nil => simp [Satisfies]
  | cons q qs ih =>
    simp only [List.map_cons, Satisfies, List.mem_cons, forall_eq_or_imp] at *
    exact and_congr (holds_map r f q) ih

@[simp] theorem satisfies_singleton {σ : Type} (f : σ → ℕ → ℕ) (q : Clause σ) :
    Satisfies f [q] ↔ Holds f q := by simp [Satisfies]

@[simp] theorem satisfies_cons {σ : Type} (f : σ → ℕ → ℕ)
    (q : Clause σ) (qs : List (Clause σ)) :
    Satisfies f (q :: qs) ↔ Holds f q ∧ Satisfies f qs := by
  simp [Satisfies]

end ClauseSyntax
open ClauseSyntax

abbrev UnarySymbols (c : PrimitiveCode) := Slots c ⊕ Fin 4

def semanticAssignment (c : PrimitiveCode) (g : ℕ → ℕ) (F : Assignment c) :
    UnarySymbols c → ℕ → ℕ :=
  Sum.elim F (fun i => if i = 0 then Nat.succ else if i = 1 then fun n => n.unpair.1
    else if i = 2 then fun n => n.unpair.2 else g)

def outputSlot : (c : PrimitiveCode) → Slots c
  | .pair _ _ | .comp _ _ | .prec _ _ => Sum.inl ()
  | .zero | .succ | .left | .right | .oracle => ()

theorem outputSlot_apply (c : PrimitiveCode) (F : Assignment c) :
    F (outputSlot c) = output c F := by cases c <;> rfl

/-- Renaming preserves the four fixed operation symbols. -/
def liftSymbols {c d : PrimitiveCode} (r : Slots c → Slots d) :
    UnarySymbols c → UnarySymbols d := Sum.map r id

@[simp] theorem semanticAssignment_lift {c d : PrimitiveCode} (r : Slots c → Slots d)
    (g : ℕ → ℕ) (F : Assignment d) :
    semanticAssignment d g F ∘ liftSymbols r = semanticAssignment c g (F ∘ r) := by
  funext s
  cases s <;> rfl

def out {c : PrimitiveCode} {n : ℕ} (t : ComputationTerm (UnarySymbols c) (Fin n)) :=
  ComputationTerm.unary (Sum.inl (outputSlot c)) t

def child {c d : PrimitiveCode} {n : ℕ} (r : Slots c → Slots d)
    (t : ComputationTerm (UnarySymbols d) (Fin n)) :=
  ComputationTerm.unary (Sum.inl (r (outputSlot c))) t

def baseClause (c : PrimitiveCode) (rhs : ComputationTerm (UnarySymbols c) (Fin 1)) :
    Clause (UnarySymbols c) := ⟨1, out (.var 0), rhs⟩

/-- A finite list of literal equations, with one or two universally bound numbers. -/
def clauses : (c : PrimitiveCode) → List (Clause (UnarySymbols c))
  | .zero => [baseClause .zero .zero]
  | .succ => [baseClause .succ (.unary (Sum.inr 0) (.var 0))]
  | .left => [baseClause .left (.unary (Sum.inr 1) (.var 0))]
  | .right => [baseClause .right (.unary (Sum.inr 2) (.var 0))]
  | .oracle => [baseClause .oracle (.unary (Sum.inr 3) (.var 0))]
  | .pair c d =>
    (clauses c).map (map (liftSymbols (Sum.inr ∘ Sum.inl))) ++
    (clauses d).map (map (liftSymbols (Sum.inr ∘ Sum.inr))) ++
    [baseClause (.pair c d) (.pair
      (child (Sum.inr ∘ Sum.inl) (.var 0)) (child (Sum.inr ∘ Sum.inr) (.var 0)))]
  | .comp c d =>
    (clauses c).map (map (liftSymbols (Sum.inr ∘ Sum.inl))) ++
    (clauses d).map (map (liftSymbols (Sum.inr ∘ Sum.inr))) ++
    [baseClause (.comp c d)
      (child (Sum.inr ∘ Sum.inl) (child (Sum.inr ∘ Sum.inr) (.var 0)))]
  | .prec c d =>
    (clauses c).map (map (liftSymbols (Sum.inr ∘ Sum.inl))) ++
    (clauses d).map (map (liftSymbols (Sum.inr ∘ Sum.inr))) ++
    [⟨1, out (.pair (.var 0) .zero), child (Sum.inr ∘ Sum.inl) (.var 0)⟩,
     ⟨2, out (.pair (.var 0) (.unary (Sum.inr 0) (.var 1))),
      child (Sum.inr ∘ Sum.inr)
        (.pair (.var 0) (.pair (.var 1) (out (.pair (.var 0) (.var 1)))))⟩]

theorem eval_child {c d : PrimitiveCode} {n : ℕ} (r : Slots c → Slots d)
    (g : ℕ → ℕ) (F : Assignment d) (v : Fin n → ℕ)
    (t : ComputationTerm (UnarySymbols d) (Fin n)) :
    (child r t).eval 0 (semanticAssignment d g F) Nat.pair v =
      output c (F ∘ r) (t.eval 0 (semanticAssignment d g F) Nat.pair v) := by
  change (F ∘ r) (outputSlot c) _ = _
  exact congrFun (outputSlot_apply c (F ∘ r)) _

/-- No semantic correctness is assumed: the finite syntax is exactly the original
node equations for an arbitrary oracle and arbitrary assignment. -/
theorem satisfies_clauses_iff (c : PrimitiveCode) (g : ℕ → ℕ) (F : Assignment c) :
    Satisfies (semanticAssignment c g F) (clauses c) ↔ Equations c g F := by
  induction c with
  | zero | succ | left | right | oracle =>
    simp only [clauses, satisfies_singleton, Holds, baseClause, out, ComputationTerm.eval]
    simp [semanticAssignment, outputSlot, Equations, Nat.succ_eq_add_one]
    constructor
    · intro h n; exact h (fun _ => n)
    · intro h v; exact h (v 0)
  | pair c d hc hd | comp c d hc hd =>
    simp only [clauses, satisfies_append, satisfies_map, semanticAssignment_lift,
      satisfies_singleton, hc, hd]
    simp only [Holds, baseClause, out, eval_child, ComputationTerm.eval]
    simp only [semanticAssignment, outputSlot, Sum.elim_inl, Equations,
      Function.comp_def, and_assoc]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    constructor
    · intro h n; exact h (fun _ => n)
    · intro h v; exact h (v 0)
  | prec c d hc hd =>
    simp only [clauses, satisfies_append, satisfies_map, semanticAssignment_lift, hc, hd]
    rw [satisfies_cons, satisfies_singleton]
    simp only [Holds, out, eval_child, ComputationTerm.eval]
    simp only [semanticAssignment, outputSlot, Sum.elim_inl, Sum.elim_inr,
      reduceIte, Nat.succ_eq_add_one, Equations, Function.comp_def, and_assoc]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr
    · constructor
      · intro h a; exact h (fun _ => a)
      · intro h v; exact h (v 0)
    · constructor
      · intro h a n; exact h ![a,n]
      · intro h v; exact h (v 0) (v 1)

/-- The actual evaluator constructs a satisfying assignment for every program. -/
theorem canonicalAssignment_satisfies_clauses (c : PrimitiveCode) (g : ℕ → ℕ) :
    Satisfies (semanticAssignment c g (canonicalAssignment c g)) (clauses c) :=
  (satisfies_clauses_iff c g _).2 (canonicalAssignment_equations c g)

/-- Every satisfying assignment has the intended operational output. -/
theorem output_eq_eval_of_satisfies_clauses (c : PrimitiveCode) (g : ℕ → ℕ)
    (F : Assignment c) (h : Satisfies (semanticAssignment c g F) (clauses c)) :
    output c F = eval g c :=
  output_eq_eval c g F ((satisfies_clauses_iff c g F).1 h)

end TuringJump.Coding.PrimitiveCode
