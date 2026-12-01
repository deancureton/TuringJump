module

public import TuringJump.Coding.Relations.FunctionRecognition
public import TuringJump.OrderLanguage.ArithmeticFormula

/-! # Pure-order total-function graph recognition -/

@[expose] public section

namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

private theorem realize_unary {α : Type} (p : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula p x).Realize w ↔ Coding.decodedUnary (w ∘ p) (w x) := by
  simp only [decodedUnaryFormula,Formula.realize_relabel,Coding.decodedUnary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun _ : Fin 1 => x) p =
      Sum.elim (fun _ => w x) (w ∘ p) := by
    funext i
    cases i <;> rfl
  rw [h]

private theorem realize_binary {α : Type} (p : RelationParams 2 → α) (x y : α)
    (w : α → ClassicalDegree) :
    (decodedBinaryFormula p x y).Realize w ↔ Coding.decodedBinary (w ∘ p) (w x) (w y) := by
  simp only [decodedBinaryFormula,Formula.realize_relabel,Coding.decodedBinary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun i : Fin 2 => if i = 0 then x else y) p =
      Sum.elim (fun i => if i = 0 then w x else w y) (w ∘ p) := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply,Sum.elim_inl]; split <;> rfl
    | inr i => rfl
  rw [h]

noncomputable def normalizedBinaryFormula {α : Type} (d : RelationParams 1 → α)
    (p : RelationParams 2 → α) (x y : α) : Language.order.Formula α :=
  (decodedUnaryFormula d x ⊓ decodedUnaryFormula d y) ⊓ decodedBinaryFormula p x y

theorem realize_normalizedBinaryFormula {α : Type} (d : RelationParams 1 → α)
    (p : RelationParams 2 → α) (x y : α) (w : α → ClassicalDegree) :
    (normalizedBinaryFormula d p x y).Realize w ↔
      Coding.normalizedBinary (w ∘ d) (w ∘ p) (w x) (w y) := by
  simp only [normalizedBinaryFormula,Formula.realize_inf,realize_unary,
    realize_binary,Coding.normalizedBinary,and_assoc]

noncomputable def functionAxiomsFormula {α : Type}
    (d : RelationParams 1 → α) (p : RelationParams 2 → α) : Language.order.Formula α :=
  ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())).imp
    ((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ d) (Sum.inr ()) ⊓
      decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ p)
        (Sum.inl (Sum.inr ())) (Sum.inr ())).iExsUnique Unit)).iAlls Unit

private theorem unique_unit {M : Type} (P : M → Prop) :
    (∃! a : Unit → M, P (a ())) ↔ ∃! x, P x := by
  constructor
  · rintro ⟨a,ha,hu⟩
    refine ⟨a (),ha,?_⟩
    intro y hy
    exact congrFun (hu (fun _ => y) hy) ()
  · rintro ⟨x,hx,hu⟩
    refine ⟨fun _ => x,hx,?_⟩
    intro a ha
    funext u
    cases u
    exact hu (a ()) ha

theorem realize_functionAxiomsFormula {α : Type} (d : RelationParams 1 → α)
    (p : RelationParams 2 → α) (w : α → ClassicalDegree) :
    (functionAxiomsFormula d p).Realize w ↔ Coding.FunctionAxioms (w ∘ d) (w ∘ p) := by
  simp only [functionAxiomsFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExsUnique,Formula.realize_inf,realize_unary,realize_binary]
  change (∀ a : Unit → ClassicalDegree, Coding.decodedUnary (w ∘ d) (a ()) →
    ∃! b : Unit → ClassicalDegree,
      Coding.decodedUnary (w ∘ d) (b ()) ∧ Coding.decodedBinary (w ∘ p) (a ()) (b ())) ↔ _
  constructor
  · intro h x hx
    exact (unique_unit _).mp (h (fun _ => x) hx)
  · intro h a ha
    exact (unique_unit _).mpr (h (a ()) ha)

/-- Public satisfaction interface for a relabeled unary code. -/
theorem realize_unaryCodeFormula {α : Type} (p : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula p x).Realize w ↔ Coding.decodedUnary (w ∘ p) (w x) :=
  realize_unary p x w

/-- Public satisfaction interface for a relabeled binary code. -/
theorem realize_binaryCodeFormula {α : Type} (p : RelationParams 2 → α) (x y : α)
    (w : α → ClassicalDegree) :
    (decodedBinaryFormula p x y).Realize w ↔ Coding.decodedBinary (w ∘ p) (w x) (w y) :=
  realize_binary p x y w

end TuringJump.OrderLanguage
