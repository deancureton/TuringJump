module

import TuringJump.ModelTheory.Quantifiers

public import TuringJump.OrderLanguage.InductionFormula
public import TuringJump.Coding.Arithmetic.Recognition

/-! # A fixed pure-order formula recognizing actual standard arithmetic -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- Fifty-three free degree variables: domain, successor, zero, addition and multiplication. -/
abbrev ArithmeticParams := InductionParams ⊕ (RelationParams 3 ⊕ RelationParams 3)


/-- Relabel the ternary pure-order template, retaining all three ordered arguments. -/
noncomputable def decodedTernaryFormula {α : Type*} (p : RelationParams 3 → α)
    (x y z : α) : Language.order.Formula α :=
  (relationFormula 3).relabel (Sum.elim ![x,y,z] p)

private theorem realize_decodedTernaryFormula {α : Type*} (p : RelationParams 3 → α)
    (x y z : α) (w : α → ClassicalDegree) :
    (decodedTernaryFormula p x y z).Realize w ↔
      Coding.decodedTernary (w ∘ p) (w x) (w y) (w z) := by
  simp only [decodedTernaryFormula, Formula.realize_relabel,
    Coding.decodedTernary, Coding.decodedRelation]
  have he : w ∘ Sum.elim ![x,y,z] p = Sum.elim ![w x,w y,w z] (w ∘ p) := by
    funext i
    cases i with
    | inl i => fin_cases i <;> rfl
    | inr i => rfl
  rw [he]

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



/-- Literal addition axioms compiled into finite pure-order syntax. -/
noncomputable def additionAxiomsFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a : RelationParams 3 → α) (z : α) : Language.order.Formula α := by
  let A1 := (α ⊕ Unit)
  let d1 : RelationParams 1 → A1 := fun i => Sum.inl (d i)
  let s1 : RelationParams 2 → A1 := fun i => Sum.inl (s i)
  let a1 : RelationParams 3 → A1 := fun i => Sum.inl (a i)
  let x10 : A1 := Sum.inr ()
  let A2 := ((α ⊕ Unit) ⊕ Unit)
  let d2 : RelationParams 1 → A2 := fun i => Sum.inl (Sum.inl (d i))
  let s2 : RelationParams 2 → A2 := fun i => Sum.inl (Sum.inl (s i))
  let a2 : RelationParams 3 → A2 := fun i => Sum.inl (Sum.inl (a i))
  let x20 : A2 := Sum.inl (Sum.inr ())
  let x21 : A2 := Sum.inr ()
  let A3 := (((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let d3 : RelationParams 1 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (d i)))
  let s3 : RelationParams 2 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (s i)))
  let a3 : RelationParams 3 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (a i)))
  let x30 : A3 := Sum.inl (Sum.inl (Sum.inr ()))
  let x31 : A3 := Sum.inl (Sum.inr ())
  let x32 : A3 := Sum.inr ()
  let A5 := (((((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let d5 : RelationParams 1 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (d i)))))
  let s5 : RelationParams 2 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (s i)))))
  let a5 : RelationParams 3 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (a i)))))
  let x50 : A5 := Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))
  let x51 : A5 := Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))
  let x52 : A5 := Sum.inl (Sum.inl (Sum.inr ()))
  let x53 : A5 := Sum.inl (Sum.inr ())
  let x54 : A5 := Sum.inr ()
  let total :=
    ((decodedUnaryFormula d2 x20).imp ((decodedUnaryFormula d2 x21).imp
      (((decodedUnaryFormula d3 x32) ⊓ decodedTernaryFormula a3 x30 x31 x32).iExsUnique Unit))).iAlls Unit |>.iAlls Unit
  let base :=
    ((decodedUnaryFormula d1 x10).imp
      (decodedTernaryFormula a1 x10 (Sum.inl z) x10 )).iAlls Unit
  let step :=
    ((decodedUnaryFormula d5 x50).imp ((decodedUnaryFormula d5 x51).imp ((decodedUnaryFormula d5 x52).imp ((decodedUnaryFormula d5 x53).imp ((decodedUnaryFormula d5 x54).imp ((decodedTernaryFormula a5 x50 x51 x52).imp ((decodedBinaryFormula s5 x51 x53).imp ((decodedBinaryFormula s5 x52 x54).imp (decodedTernaryFormula a5 x50 x53 x54))))))))).iAlls Unit |>.iAlls Unit |>.iAlls Unit |>.iAlls Unit |>.iAlls Unit
  exact total ⊓ (base ⊓ step)

/-- Exact realization for arbitrary tuples, with no standardness assumption. -/
theorem realize_additionAxiomsFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a : RelationParams 3 → α) (z : α) (w : α → ClassicalDegree) :
    (additionAxiomsFormula d s a z).Realize w ↔
      Coding.AdditionAxioms (w ∘ d) (w ∘ s) (w ∘ a) (w z) := by
  simp only [additionAxiomsFormula, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iAlls_unit, Formula.realize_iExsUnique_unit, realize_decodedUnaryFormula,
    realize_decodedBinaryFormula, realize_decodedTernaryFormula]
  rfl

/-- Literal multiplication axioms compiled into finite pure-order syntax. -/
noncomputable def multiplicationAxiomsFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a : RelationParams 3 → α) (b : RelationParams 3 → α) (z : α) : Language.order.Formula α := by
  let A1 := (α ⊕ Unit)
  let d1 : RelationParams 1 → A1 := fun i => Sum.inl (d i)
  let s1 : RelationParams 2 → A1 := fun i => Sum.inl (s i)
  let a1 : RelationParams 3 → A1 := fun i => Sum.inl (a i)
  let b1 : RelationParams 3 → A1 := fun i => Sum.inl (b i)
  let x10 : A1 := Sum.inr ()
  let A2 := ((α ⊕ Unit) ⊕ Unit)
  let d2 : RelationParams 1 → A2 := fun i => Sum.inl (Sum.inl (d i))
  let s2 : RelationParams 2 → A2 := fun i => Sum.inl (Sum.inl (s i))
  let a2 : RelationParams 3 → A2 := fun i => Sum.inl (Sum.inl (a i))
  let b2 : RelationParams 3 → A2 := fun i => Sum.inl (Sum.inl (b i))
  let x20 : A2 := Sum.inl (Sum.inr ())
  let x21 : A2 := Sum.inr ()
  let A3 := (((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let d3 : RelationParams 1 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (d i)))
  let s3 : RelationParams 2 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (s i)))
  let a3 : RelationParams 3 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (a i)))
  let b3 : RelationParams 3 → A3 := fun i => Sum.inl (Sum.inl (Sum.inl (b i)))
  let x30 : A3 := Sum.inl (Sum.inl (Sum.inr ()))
  let x31 : A3 := Sum.inl (Sum.inr ())
  let x32 : A3 := Sum.inr ()
  let A5 := (((((α ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let d5 : RelationParams 1 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (d i)))))
  let s5 : RelationParams 2 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (s i)))))
  let a5 : RelationParams 3 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (a i)))))
  let b5 : RelationParams 3 → A5 := fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (b i)))))
  let x50 : A5 := Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))
  let x51 : A5 := Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))
  let x52 : A5 := Sum.inl (Sum.inl (Sum.inr ()))
  let x53 : A5 := Sum.inl (Sum.inr ())
  let x54 : A5 := Sum.inr ()
  let total :=
    ((decodedUnaryFormula d2 x20).imp ((decodedUnaryFormula d2 x21).imp
      (((decodedUnaryFormula d3 x32) ⊓ decodedTernaryFormula b3 x30 x31 x32).iExsUnique Unit))).iAlls Unit |>.iAlls Unit
  let base :=
    ((decodedUnaryFormula d1 x10).imp
      (decodedTernaryFormula b1 x10 (Sum.inl z) (Sum.inl z) )).iAlls Unit
  let step :=
    ((decodedUnaryFormula d5 x50).imp ((decodedUnaryFormula d5 x51).imp ((decodedUnaryFormula d5 x52).imp ((decodedUnaryFormula d5 x53).imp ((decodedUnaryFormula d5 x54).imp ((decodedTernaryFormula b5 x50 x51 x52).imp ((decodedTernaryFormula a5 x52 x50 x53).imp ((decodedBinaryFormula s5 x51 x54).imp (decodedTernaryFormula b5 x50 x54 x53))))))))).iAlls Unit |>.iAlls Unit |>.iAlls Unit |>.iAlls Unit |>.iAlls Unit
  exact total ⊓ (base ⊓ step)

/-- Exact realization for arbitrary tuples, with no standardness assumption. -/
theorem realize_multiplicationAxiomsFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a : RelationParams 3 → α) (b : RelationParams 3 → α) (z : α) (w : α → ClassicalDegree) :
    (multiplicationAxiomsFormula d s a b z).Realize w ↔
      Coding.MultiplicationAxioms (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ b) (w z) := by
  simp only [multiplicationAxiomsFormula, Formula.realize_inf, Formula.realize_imp,
    Formula.realize_iAlls_unit, Formula.realize_iExsUnique_unit, realize_decodedUnaryFormula,
    realize_decodedBinaryFormula, realize_decodedTernaryFormula]
  rfl

/-- The fixed formula is chosen before any degree model or parameter values. -/
noncomputable def arithmeticAxiomsFormula : Language.order.Formula ArithmeticParams := by
  let d : RelationParams 1 → ArithmeticParams := Sum.inl ∘ Sum.inl
  let s : RelationParams 2 → ArithmeticParams := Sum.inl ∘ Sum.inr ∘ Sum.inl
  let z : ArithmeticParams := Sum.inl (Sum.inr (Sum.inr ()))
  let a : RelationParams 3 → ArithmeticParams := Sum.inr ∘ Sum.inl
  let b : RelationParams 3 → ArithmeticParams := Sum.inr ∘ Sum.inr
  exact successorAxiomsFormula.relabel Sum.inl ⊓
    (codeSubsetInductionFormula.relabel Sum.inl ⊓
      (additionAxiomsFormula d s a z ⊓ multiplicationAxiomsFormula d s a b z))

/-- The fifty-three entries are ordinary free degree variables, including zero. -/
def arithmeticValuation (domain : Coding.RelationCode 1) (successor : Coding.RelationCode 2)
    (add mul : Coding.RelationCode 3) (zero : ClassicalDegree) :
    ArithmeticParams → ClassicalDegree :=
  Sum.elim (Sum.elim domain (Sum.elim successor (fun _ => zero))) (Sum.elim add mul)

/-- Literal exact semantics on arbitrary tuples; no validity or standardness premise. -/
theorem realize_arithmeticAxiomsFormula (domain : Coding.RelationCode 1)
    (successor : Coding.RelationCode 2) (add mul : Coding.RelationCode 3)
    (zero : ClassicalDegree) :
    arithmeticAxiomsFormula.Realize (arithmeticValuation domain successor add mul zero) ↔
      Coding.ArithmeticAxioms domain successor add mul zero := by
  simp only [arithmeticAxiomsFormula, Formula.realize_inf, Formula.realize_relabel,
    realize_additionAxiomsFormula, realize_multiplicationAxiomsFormula]
  change (successorAxiomsFormula.Realize
      (Sum.elim domain (Sum.elim successor (fun _ => zero))) ∧
    codeSubsetInductionFormula.Realize
      (Sum.elim domain (Sum.elim successor (fun _ => zero))) ∧
    Coding.AdditionAxioms domain successor add zero ∧
    Coding.MultiplicationAxioms domain successor add mul zero) ↔ _
  rw [realize_successorAxiomsFormula, realize_codeSubsetInductionFormula]
  rfl

/-- Satisfaction constructs a genuine standard arithmetic isomorphism. -/
theorem standard_arithmetic_of_realize (domain : Coding.RelationCode 1)
    (successor : Coding.RelationCode 2) (add mul : Coding.RelationCode 3)
    (zero : ClassicalDegree)
    (h : arithmeticAxiomsFormula.Realize (arithmeticValuation domain successor add mul zero)) :
    ∃ e : ℕ ≃ Coding.DecodedDomain domain, (e 0).1 = zero ∧
      (∀ m n, Coding.decodedBinary successor (e m).1 (e n).1 ↔ n = m+1) ∧
      (∀ m n k, Coding.decodedTernary add (e m).1 (e n).1 (e k).1 ↔ k = m+n) ∧
      (∀ m n k, Coding.decodedTernary mul (e m).1 (e n).1 (e k).1 ↔ k = m*n) :=
  Coding.exists_standard_decoded_arithmetic domain successor add mul zero
    ((realize_arithmeticAxiomsFormula domain successor add mul zero).mp h)


end TuringJump.OrderLanguage
