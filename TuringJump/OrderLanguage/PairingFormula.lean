module

public import TuringJump.OrderLanguage.ArithmeticFormula
public import TuringJump.Coding.Arithmetic.PairingRecognition

/-! # Finite pure-order square pairing syntax -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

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

/-- Compile the literal four-witness square pairing graph in the order language. -/
noncomputable def pairingFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a m : RelationParams 3 → α) (x y z : α) :
    Language.order.Formula α := by
  let d' : RelationParams 1 → α ⊕ Fin 4 := Sum.inl ∘ d
  let s' : RelationParams 2 → α ⊕ Fin 4 := Sum.inl ∘ s
  let a' : RelationParams 3 → α ⊕ Fin 4 := Sum.inl ∘ a
  let m' : RelationParams 3 → α ⊕ Fin 4 := Sum.inl ∘ m
  let w : Fin 4 → α ⊕ Fin 4 := Sum.inr
  let body : Language.order.Formula (α ⊕ Fin 4) :=
    (Formula.iInf fun i => decodedUnaryFormula d' (w i)) ⊓
    ((decodedBinaryFormula s' (Sum.inl x) (w 0) ⊓
      (decodedTernaryFormula a' (w 0) (w 1) (Sum.inl y) ⊓
      (decodedTernaryFormula m' (Sum.inl y) (Sum.inl y) (w 2) ⊓
       decodedTernaryFormula a' (w 2) (Sum.inl x) (Sum.inl z)))) ⊔
     (decodedTernaryFormula a' (Sum.inl y) (w 1) (Sum.inl x) ⊓
      (decodedTernaryFormula m' (Sum.inl x) (Sum.inl x) (w 2) ⊓
      (decodedTernaryFormula a' (w 2) (Sum.inl x) (w 3) ⊓
       decodedTernaryFormula a' (w 3) (Sum.inl y) (Sum.inl z)))))
  exact decodedUnaryFormula d x ⊓ (decodedUnaryFormula d y ⊓
    (decodedUnaryFormula d z ⊓ body.iExs (Fin 4)))

/-- Exact semantics for all parameter assignments, before arithmetic recognition. -/
theorem realize_pairingFormula {α : Type*} (d : RelationParams 1 → α)
    (s : RelationParams 2 → α) (a m : RelationParams 3 → α) (x y z : α)
    (v : α → ClassicalDegree) :
    (pairingFormula d s a m x y z).Realize v ↔
      Coding.PairingGraph (v ∘ d) (v ∘ s) (v ∘ a) (v ∘ m) (v x) (v y) (v z) := by
  simp only [pairingFormula, Formula.realize_inf, Formula.realize_sup,
    Formula.realize_iInf, Formula.realize_iExs, realize_decodedUnaryFormula,
    realize_decodedBinaryFormula, realize_decodedTernaryFormula]
  rfl


end TuringJump.OrderLanguage
