module

public import TuringJump.OrderLanguage.AssignmentFormula

/-! # Finite local extension syntax with cross-model degree comparison

Different models' object names are not compared as if they were native degree
names. The supplied cross-model formula compares their original trace degrees.
-/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

def AssignmentExtensionCondition (real₀ real₁ : ClassicalDegree → Prop)
    (eqDegree : ClassicalDegree → ClassicalDegree → Prop)
    (I₀ I₁ : ClassicalDegree → Prop) (G₀ G₁ : ClassicalDegree → ClassicalDegree → Prop) : Prop :=
  (∀ y, I₀ y → I₁ y) ∧
    ∀ x, real₀ x → ∃ x', real₁ x' ∧ eqDegree x x' ∧ ∀ y, G₀ x y ↔ G₁ x' y

noncomputable def localAssignmentExtensionFormula {α : Type}
    (real₀ real₁ : Language.order.Formula (α ⊕ Unit))
    (eqDegree : Language.order.Formula (α ⊕ Fin 2))
    (I₀ I₁ : RelationParams 1 → α) (G₀ G₁ : RelationParams 2 → α) : Language.order.Formula α :=
  (((decodedUnaryFormula (Sum.inl ∘ I₀) (Sum.inr ())).imp
      (decodedUnaryFormula (Sum.inl ∘ I₁) (Sum.inr ()))).iAlls Unit) ⊓
  ((real₀.imp
    ((real₁.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ => Sum.inr ())) ⊓
      (eqDegree.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
        (fun i => if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr ())) ⊓
      (((decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ G₀)
          (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())).iff
        (decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ G₁)
          (Sum.inl (Sum.inr ())) (Sum.inr ()))).iAlls Unit))).iExs Unit)).iAlls Unit)

theorem realize_localAssignmentExtensionFormula {α : Type}
    (real₀ real₁ : Language.order.Formula (α ⊕ Unit))
    (eqDegree : Language.order.Formula (α ⊕ Fin 2))
    (I₀ I₁ : RelationParams 1 → α) (G₀ G₁ : RelationParams 2 → α)
    (w : α → ClassicalDegree) :
    (localAssignmentExtensionFormula real₀ real₁ eqDegree I₀ I₁ G₀ G₁).Realize w ↔
      AssignmentExtensionCondition
        (fun x => real₀.Realize (Sum.elim w (fun _ => x)))
        (fun x => real₁.Realize (Sum.elim w (fun _ => x)))
        (fun x x' => eqDegree.Realize (Sum.elim w ![x,x']))
        (decodedUnary (w ∘ I₀)) (decodedUnary (w ∘ I₁))
        (decodedBinary (w ∘ G₀)) (decodedBinary (w ∘ G₁)) := by
  have hreal (x x' : Unit → ClassicalDegree) :
      (Sum.elim (Sum.elim w x) x') ∘ Sum.elim (Sum.inl ∘ Sum.inl) (fun _ : Unit => Sum.inr ()) =
        Sum.elim w x' := by
    funext u; rcases u with u | u <;> rfl
  have heq (x x' : Unit → ClassicalDegree) :
      (Sum.elim (Sum.elim w x) x') ∘ Sum.elim (Sum.inl ∘ Sum.inl)
        (fun i : Fin 2 => if i = 0 then Sum.inl (Sum.inr ()) else Sum.inr ()) =
        Sum.elim w ![x (),x' ()] := by
    funext u; rcases u with u | u
    · rfl
    · fin_cases u <;> rfl
  simp only [localAssignmentExtensionFormula,Formula.realize_inf,Formula.realize_iAlls,
    Formula.realize_iExs,Formula.realize_imp,Formula.realize_iff,Formula.realize_relabel,
    realize_unaryCodeFormula,realize_binaryCodeFormula,hreal,heq]
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨hI,hG⟩
    refine ⟨fun y hy => hI (fun _ => y) hy,?_⟩
    intro x hx
    obtain ⟨x',hx',he,hg⟩ := hG (fun _ => x) hx
    exact ⟨x' (),hx',he,fun y => hg (fun _ => y)⟩
  · rintro ⟨hI,hG⟩
    refine ⟨fun y hy => hI (y ()) hy,?_⟩
    intro x hx
    obtain ⟨x',hx',he,hg⟩ := hG (x ()) hx
    exact ⟨fun _ => x',hx',he,fun y => hg (y ())⟩

end TuringJump.OrderLanguage
