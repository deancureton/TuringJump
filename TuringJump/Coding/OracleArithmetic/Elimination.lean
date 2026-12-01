module

public import TuringJump.Coding.OracleArithmetic.Syntax

/-! # Elimination of finite families of primitive oracle programs

Auxiliary functions are universally quantified outside the first-order formula.
The antecedent is a finite conjunction of actual universally closed equations.
Canonical assignments are constructed from the evaluator; correctness of any
assignment follows from the checked primitive-equation uniqueness theorem.
-/

@[expose] public section

namespace TuringJump.Coding.OracleArithmetic
open PrimitiveCode PrimitiveCode.ClauseSyntax

namespace Term

/-- Replace each named unary operation by a literal term with one argument. -/
def bindPrograms (r : σ → Term τ Unit) : Term σ α → Term τ α
  | .var a => .var a
  | .zero => .zero
  | .succ t => .succ (bindPrograms r t)
  | .pair t u => .pair (bindPrograms r t) (bindPrograms r u)
  | .left t => .left (bindPrograms r t)
  | .right t => .right (bindPrograms r t)
  | .oracle t => .oracle (bindPrograms r t)
  | .program s t => (r s).subst (fun _ => bindPrograms r t)

@[simp] theorem eval_bindPrograms (r : σ → Term τ Unit) (p : τ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : α → ℕ) (t : Term σ α) :
    (t.bindPrograms r).eval p g v =
      t.eval (fun s n => (r s).eval p g (fun _ => n)) g v := by
  induction t <;> simp_all [bindPrograms, eval]

end Term

namespace Formula

def bindPrograms (r : σ → Term τ Unit) : Formula σ α → Formula τ α
  | .equal t u => .equal (t.bindPrograms r) (u.bindPrograms r)
  | .falsum => .falsum
  | .imp φ ψ => .imp (bindPrograms r φ) (bindPrograms r ψ)
  | .all φ => .all (bindPrograms r φ)

@[simp] theorem eval_bindPrograms (r : σ → Term τ Unit) (p : τ → ℕ → ℕ)
    (g : ℕ → ℕ) (v : α → ℕ) (φ : Formula σ α) :
    (φ.bindPrograms r).eval p g v ↔
      φ.eval (fun s n => (r s).eval p g (fun _ => n)) g v := by
  induction φ <;> simp_all [bindPrograms, eval]

/-- Close precisely the finite block of number variables, leaving α free. -/
def allFin : (n : ℕ) → Formula σ (Fin n ⊕ α) → Formula σ α
  | 0, φ => φ.rename (Sum.elim Fin.elim0 id)
  | n+1, φ => .all (allFin n (φ.rename
      (Sum.elim (Fin.cases (Sum.inr none) (fun i => Sum.inl i)) (Sum.inr ∘ some))))

@[simp] theorem eval_allFin (n : ℕ) (φ : Formula σ (Fin n ⊕ α))
    (p : σ → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ) :
    (allFin n φ).eval p g v ↔ ∀ w : Fin n → ℕ, φ.eval p g (Sum.elim w v) := by
  induction n generalizing α with
  | zero =>
    simp only [allFin, eval_rename]
    constructor
    · intro h w
      convert h using 1
      funext a; rcases a with a | a
      · exact Fin.elim0 a
      · rfl
    · intro h
      convert h Fin.elim0 using 1
      funext a; rcases a with a | a
      · exact Fin.elim0 a
      · rfl
  | succ n ih =>
    simp only [allFin, eval, ih, eval_rename]
    constructor
    · intro h w
      convert h (w 0) (fun i => w i.succ) using 1
      funext a; rcases a with a | a
      · refine Fin.cases ?_ (fun i => ?_) a <;> rfl
      · rfl
    · intro h k w
      convert h (Fin.cons k w) using 1
      funext a; rcases a with a | a
      · refine Fin.cases ?_ (fun i => ?_) a <;> rfl
      · rfl

def conjunction : List (Formula σ α) → Formula σ α
  | [] => .imp .falsum .falsum
  | φ :: ψs => conj φ (conjunction ψs)

@[simp] theorem eval_conjunction (ψs : List (Formula σ α)) :
    (conjunction ψs).eval p g v ↔ ∀ ψ ∈ ψs, ψ.eval p g v := by
  induction ψs with
  | nil => simp [conjunction, eval]
  | cons ψ ψs ih => simp [conjunction, ih]

end Formula

/-- Disjoint finite slots for all nodes of all the fixed programs. -/
abbrev AuxSlots (c : σ → PrimitiveCode) := Σ s, Slots (c s)

noncomputable instance auxSlotsFintype [Fintype σ] (c : σ → PrimitiveCode) :
    Fintype (AuxSlots c) := inferInstance

def canonicalAux (c : σ → PrimitiveCode) (g : ℕ → ℕ) : AuxSlots c → ℕ → ℕ :=
  fun s => canonicalAssignment (c s.1) g s.2

def replacement (c : σ → PrimitiveCode) (s : σ) : Term (AuxSlots c) Unit :=
  .program ⟨s, outputSlot (c s)⟩ (.var ())

def eliminate (c : σ → PrimitiveCode) (φ : Formula σ α) : Formula (AuxSlots c) α :=
  φ.bindPrograms (replacement c)

/-- Translate an existing literal computation term, interpreting its four fixed
symbols by successor, projections and the original oracle. -/
def clauseTerm (c : σ → PrimitiveCode) (s : σ) :
    OrderLanguage.ComputationTerm (UnarySymbols (c s)) α → Term (AuxSlots c) α
  | .var a => .var a
  | .zero => .zero
  | .pair t u => .pair (clauseTerm c s t) (clauseTerm c s u)
  | .unary (Sum.inl i) t => .program ⟨s,i⟩ (clauseTerm c s t)
  | .unary (Sum.inr i) t =>
    if i = 0 then .succ (clauseTerm c s t)
    else if i = 1 then .left (clauseTerm c s t)
    else if i = 2 then .right (clauseTerm c s t)
    else .oracle (clauseTerm c s t)

@[simp] theorem eval_clauseTerm (c : σ → PrimitiveCode) (s : σ)
    (F : AuxSlots c → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ)
    (t : OrderLanguage.ComputationTerm (UnarySymbols (c s)) α) :
    (clauseTerm c s t).eval F g v =
      t.eval 0 (semanticAssignment (c s) g (fun i => F ⟨s,i⟩)) Nat.pair v := by
  induction t with
  | var a => rfl
  | zero => rfl
  | pair t u ht hu => simp [clauseTerm, Term.eval, OrderLanguage.ComputationTerm.eval, ht, hu]
  | unary i t ht =>
    rcases i with i | i
    · simp [clauseTerm, Term.eval, OrderLanguage.ComputationTerm.eval, ht, semanticAssignment]
    · fin_cases i <;>
        simp [clauseTerm, Term.eval, OrderLanguage.ComputationTerm.eval, ht, semanticAssignment]

def clauseFormula (c : σ → PrimitiveCode) (s : σ) (q : Clause (UnarySymbols (c s))) :
    Formula (AuxSlots c) α :=
  Formula.allFin q.1 (.equal ((clauseTerm c s q.2.1).rename Sum.inl)
    ((clauseTerm c s q.2.2).rename Sum.inl))

@[simp] theorem eval_clauseFormula (c : σ → PrimitiveCode) (s : σ)
    (q : Clause (UnarySymbols (c s))) (F : AuxSlots c → ℕ → ℕ)
    (g : ℕ → ℕ) (v : α → ℕ) :
    (clauseFormula c s q).eval F g v ↔
      Holds (semanticAssignment (c s) g (fun i => F ⟨s,i⟩)) q := by
  simp [clauseFormula, Formula.eval, Holds, Function.comp_def]

/-- A concrete finite formula: only natural quantifiers and literal equations. -/
noncomputable def definingFormula [Fintype σ] (c : σ → PrimitiveCode) :
    Formula (AuxSlots c) α :=
  Formula.conjunction ((Finset.univ.toList).flatMap fun s =>
    (clauses (c s)).map (clauseFormula c s))

@[simp] theorem eval_definingFormula [Fintype σ] (c : σ → PrimitiveCode)
    (F : AuxSlots c → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ) :
    (definingFormula c).eval F g v ↔
      ∀ s, Satisfies (semanticAssignment (c s) g (fun i => F ⟨s,i⟩)) (clauses (c s)) := by
  classical
  rw [definingFormula, Formula.eval_conjunction]
  constructor
  · intro h s q hq
    apply (eval_clauseFormula c s q F g v).1
    apply h
    apply List.mem_flatMap.mpr
    exact ⟨s, by simp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩
  · intro h ψ hψ
    obtain ⟨s, _, hψ⟩ := List.mem_flatMap.mp hψ
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hψ
    exact (eval_clauseFormula c s q F g v).2 (h s q hq)

theorem canonicalAux_satisfies [Fintype σ] (c : σ → PrimitiveCode)
    (g : ℕ → ℕ) (v : α → ℕ) :
    (definingFormula c).eval (canonicalAux c g) g v := by
  rw [eval_definingFormula]
  intro s
  exact canonicalAssignment_satisfies_clauses (c s) g

theorem eval_eliminate_of_clauses [Fintype σ] (c : σ → PrimitiveCode)
    (φ : Formula σ α) (F : AuxSlots c → ℕ → ℕ) (g : ℕ → ℕ) (v : α → ℕ)
    (h : (definingFormula c).eval F g v) :
    (eliminate c φ).eval F g v ↔ φ.eval (fun s => PrimitiveCode.eval g (c s)) g v := by
  rw [eliminate, Formula.eval_bindPrograms]
  have he : (fun s n => (replacement c s).eval F g (fun _ => n)) =
      (fun s => PrimitiveCode.eval g (c s)) := by
    funext s n
    have hs := output_eq_eval_of_satisfies_clauses (c s) g
      (fun i => F ⟨s,i⟩) ((eval_definingFormula c F g v).1 h s)
    change F ⟨s,outputSlot (c s)⟩ n = _
    rw [← hs, ← outputSlot_apply]
  rw [he]

/-- Actual program elimination; existence is discharged by canonicalAux. -/
theorem eval_iff_forall_aux [Fintype σ] (c : σ → PrimitiveCode)
    (φ : Formula σ α) (g : ℕ → ℕ) (v : α → ℕ) :
    φ.eval (fun s => PrimitiveCode.eval g (c s)) g v ↔
      ∀ F : AuxSlots c → ℕ → ℕ,
        (definingFormula c).eval F g v → (eliminate c φ).eval F g v := by
  constructor
  · intro h F hF
    exact (eval_eliminate_of_clauses c φ F g v hF).2 h
  · intro h
    have hc := canonicalAux_satisfies c g v
    exact (eval_eliminate_of_clauses c φ _ g v hc).1 (h _ hc)

/-- The first-order matrix under the universal auxiliary-function block. -/
noncomputable def eliminationMatrix [Fintype σ] (c : σ → PrimitiveCode)
    (φ : Formula σ α) : Formula (AuxSlots c) α :=
  .imp (definingFormula c) (eliminate c φ)

theorem eval_iff_forall_matrix [Fintype σ] (c : σ → PrimitiveCode)
    (φ : Formula σ α) (g : ℕ → ℕ) (v : α → ℕ) :
    φ.eval (fun s => PrimitiveCode.eval g (c s)) g v ↔
      ∀ F : AuxSlots c → ℕ → ℕ, (eliminationMatrix c φ).eval F g v :=
  eval_iff_forall_aux c φ g v

/-- The finitely many literal primitive-code constants occurring in a formula. -/
noncomputable def programSupport (φ : Formula PrimitiveCode α) : Finset PrimitiveCode := by
  classical
  exact φ.programs.toFinset

abbrev SupportedPrograms (φ : Formula PrimitiveCode α) :=
  Option {s // s ∈ programSupport φ}

noncomputable instance supportedProgramsFintype (φ : Formula PrimitiveCode α) :
    Fintype (SupportedPrograms φ) := by
  classical
  unfold SupportedPrograms
  infer_instance

noncomputable def selectProgram (φ : Formula PrimitiveCode α) (s : PrimitiveCode) :
    SupportedPrograms φ := by
  classical
  exact if h : s ∈ programSupport φ then some ⟨s,h⟩ else none

def supportedCode (φ : Formula PrimitiveCode α) : SupportedPrograms φ → PrimitiveCode
  | none => .zero
  | some s => s.val

noncomputable def restrictPrograms (φ : Formula PrimitiveCode α) :
    Formula (SupportedPrograms φ) α :=
  φ.bindPrograms (fun s => .program (selectProgram φ s) (.var ()))

theorem eval_restrictPrograms (φ : Formula PrimitiveCode α) (g : ℕ → ℕ) (v : α → ℕ) :
    (restrictPrograms φ).eval (fun s => PrimitiveCode.eval g (supportedCode φ s)) g v ↔
      φ.eval (PrimitiveCode.eval g) g v := by
  classical
  rw [restrictPrograms, Formula.eval_bindPrograms]
  apply Formula.eval_congr_programs
  intro s hs
  have hm : s ∈ programSupport φ := by simpa [programSupport] using hs
  simp [Term.eval, selectProgram, hm, supportedCode]


end TuringJump.Coding.OracleArithmetic
