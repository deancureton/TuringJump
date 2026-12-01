module

import TuringJump.ModelTheory.Quantifiers

public import TuringJump.Coding.Standard.PeanoRecognition

/-! Finite pure-order syntax for induction over every coded subset. Coding tuples
are variables, and the formula is fixed before any degree parameters are supplied. -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- Domain code, successor code, and zero: twenty-one free degree variables. -/
abbrev InductionParams := RelationParams 1 ⊕ (RelationParams 2 ⊕ Unit)


/-- Relabel a unary relation template into any chosen variable scope. -/
noncomputable def decodedUnaryFormula {α : Type*} (p : RelationParams 1 → α) (x : α) :
    Language.order.Formula α :=
  (relationFormula 1).relabel (Sum.elim (fun _ => x) p)

/-- Relabel a binary relation template, preserving its ordered arguments. -/
noncomputable def decodedBinaryFormula {α : Type*} (p : RelationParams 2 → α) (x y : α) :
    Language.order.Formula α :=
  (relationFormula 2).relabel (Sum.elim (fun i => if i = 0 then x else y) p)

private theorem realize_decodedUnaryFormula {α : Type*} (p : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula p x).Realize w ↔ Coding.decodedUnary (w ∘ p) (w x) := by
  simp only [decodedUnaryFormula, Formula.realize_relabel, Coding.decodedUnary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun _ : Fin 1 => x) p =
      Sum.elim (fun _ => w x) (w ∘ p) := by
    funext i; cases i <;> rfl
  rw [h]

private theorem realize_decodedBinaryFormula {α : Type*} (p : RelationParams 2 → α) (x y : α)
    (w : α → ClassicalDegree) :
    (decodedBinaryFormula p x y).Realize w ↔ Coding.decodedBinary (w ∘ p) (w x) (w y) := by
  simp only [decodedBinaryFormula, Formula.realize_relabel, Coding.decodedBinary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun i : Fin 2 => if i = 0 then x else y) p =
      Sum.elim (fun i => if i = 0 then w x else w y) (w ∘ p) := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply, Sum.elim_inl]; split <;> rfl
    | inr i => rfl
  rw [h]


/-- Quantify eight degree variables for a subset code, then express containment,
zero membership, successor closure, and totality using only finite FOL syntax. -/
noncomputable def codeSubsetInductionFormula : Language.order.Formula InductionParams := by
  let A := InductionParams ⊕ RelationParams 1
  let d : RelationParams 1 → A := fun i => Sum.inl (Sum.inl i)
  let s : RelationParams 2 → A := fun i => Sum.inl (Sum.inr (Sum.inl i))
  let z : A := Sum.inl (Sum.inr (Sum.inr ()))
  let t : RelationParams 1 → A := Sum.inr
  let containment : Language.order.Formula A :=
    ((decodedUnaryFormula (Sum.inl ∘ t) (Sum.inr ())).imp
      (decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ()))).iAlls Unit
  let closure : Language.order.Formula A :=
    ((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ d) (Sum.inl (Sum.inr ()))).imp
      ((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ d) (Sum.inr ())).imp
        ((decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ s) (Sum.inl (Sum.inr ())) (Sum.inr ())).imp
          ((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ t) (Sum.inl (Sum.inr ()))).imp
            (decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ t) (Sum.inr ())))))).iAlls Unit |>.iAlls Unit
  let total : Language.order.Formula A :=
    ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())).imp
      (decodedUnaryFormula (Sum.inl ∘ t) (Sum.inr ()))).iAlls Unit
  exact (containment.imp ((decodedUnaryFormula t z).imp (closure.imp total))).iAlls (RelationParams 1)

/-- Exact literal semantics, for arbitrary coding tuples, without validity or
standardness assumptions. -/
theorem realize_codeSubsetInductionFormula (domain : Coding.RelationCode 1)
    (successor : Coding.RelationCode 2) (zero : ClassicalDegree) :
    codeSubsetInductionFormula.Realize
      (Sum.elim domain (Sum.elim successor (fun _ => zero))) ↔
      Coding.CodeSubsetInduction domain successor zero := by
  unfold codeSubsetInductionFormula
  rw [Formula.realize_iAlls]
  simp only [Formula.realize_imp, Formula.realize_iAlls_unit, realize_decodedUnaryFormula, realize_decodedBinaryFormula]
  rfl


/-- Literal relational successor axioms, still with only the twenty-one free
parameters. Unique existence is expanded by the finite FOL compiler. -/
noncomputable def successorAxiomsFormula : Language.order.Formula InductionParams := by
  let d : RelationParams 1 → InductionParams := Sum.inl
  let s : RelationParams 2 → InductionParams := Sum.inr ∘ Sum.inl
  let z : InductionParams := Sum.inr (Sum.inr ())
  let total :=
    ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())).imp
      (((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ d) (Sum.inr ())) ⊓
        decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ s)
          (Sum.inl (Sum.inr ())) (Sum.inr ())).iExsUnique Unit)).iAlls Unit
  let noZero :=
    ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())).imp
      (decodedBinaryFormula (Sum.inl ∘ s) (Sum.inr ()) (Sum.inl z)).not).iAlls Unit
  let A3 := ((InductionParams ⊕ Unit) ⊕ Unit) ⊕ Unit
  let d3 : RelationParams 1 → A3 := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ d
  let s3 : RelationParams 2 → A3 := Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ s
  let x : A3 := Sum.inl (Sum.inl (Sum.inr ()))
  let y : A3 := Sum.inl (Sum.inr ())
  let w : A3 := Sum.inr ()
  let injective :=
    ((decodedUnaryFormula d3 x).imp ((decodedUnaryFormula d3 y).imp
      ((decodedUnaryFormula d3 w).imp ((decodedBinaryFormula s3 x w).imp
        ((decodedBinaryFormula s3 y w).imp
          ((Term.var x).equal (Term.var y))))))).iAlls Unit
      |>.iAlls Unit |>.iAlls Unit
  exact decodedUnaryFormula d z ⊓ (total ⊓ (noZero ⊓ injective))

/-- Exact semantics for all parameter tuples, with no successor function assumed. -/
theorem realize_successorAxiomsFormula (domain : Coding.RelationCode 1)
    (successor : Coding.RelationCode 2) (zero : ClassicalDegree) :
    successorAxiomsFormula.Realize
      (Sum.elim domain (Sum.elim successor (fun _ => zero))) ↔
      Coding.SuccessorAxioms domain successor zero := by
  simp only [successorAxiomsFormula, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iAlls_unit, Formula.realize_iExsUnique_unit, realize_decodedUnaryFormula,
    realize_decodedBinaryFormula, Formula.realize_not, Formula.realize_equal,
    Term.realize_var]
  rfl

end TuringJump.OrderLanguage
