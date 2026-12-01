module

public import TuringJump.OrderLanguage.FunctionFormula

/-! # Finite pure-order recognition of nonempty degree ideals -/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding

/-- Nonempty, downward closed, and upward directed. In the degree upper
semilattice this is equivalent to closure under binary joins. -/
def DegreeIdeal (P : ClassicalDegree → Prop) : Prop :=
  (∃ x, P x) ∧ (∀ x y, x ≤ y → P y → P x) ∧
    ∀ x y, P x → P y → ∃ z, P z ∧ x ≤ z ∧ y ≤ z

def orderAtom {α : Type} (x y : α) : Language.order.Formula α :=
  (Term.var (Sum.inl x)).le (Term.var (Sum.inl y))

noncomputable def idealCodeFormula {α : Type} (I : RelationParams 1 → α) :
    Language.order.Formula α :=
  ((decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr ())).iExs Unit) ⊓
  (((orderAtom (Sum.inr (0 : Fin 2)) (Sum.inr 1)).imp
      ((decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr 1)).imp
        (decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr 0)))).iAlls (Fin 2)) ⊓
  (((decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr (0 : Fin 2)) ⊓
      decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr 1)).imp
    ((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ I) (Sum.inr ()) ⊓
      (orderAtom (Sum.inl (Sum.inr 0)) (Sum.inr ()) ⊓
       orderAtom (Sum.inl (Sum.inr 1)) (Sum.inr ()))).iExs Unit)).iAlls (Fin 2))

private theorem leAtom {α : Type} (x y : α) (w : α → ClassicalDegree) :
    (orderAtom x y).Realize w ↔ w x ≤ w y := Iff.rfl

theorem realize_idealCodeFormula {α : Type} (I : RelationParams 1 → α)
    (w : α → ClassicalDegree) :
    (idealCodeFormula I).Realize w ↔ DegreeIdeal (decodedUnary (w ∘ I)) := by
  simp only [idealCodeFormula,Formula.realize_inf,Formula.realize_iExs,Formula.realize_iAlls,
    Formula.realize_imp,realize_unaryCodeFormula,leAtom,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,and_assoc]
  constructor
  · rintro ⟨⟨x,hx⟩,hlo,hdir⟩
    refine ⟨⟨x (),hx⟩,?_,?_⟩
    · intro x y hxy hy
      exact hlo ![x,y] hxy hy
    · intro x y hx hy
      obtain ⟨z,hz,hxz,hyz⟩ := hdir ![x,y] ⟨hx,hy⟩
      exact ⟨z (),hz,hxz,hyz⟩
  · rintro ⟨⟨x,hx⟩,hlo,hdir⟩
    refine ⟨⟨fun _ => x,hx⟩,?_,?_⟩
    · intro b hb hy
      exact hlo (b 0) (b 1) hb hy
    · intro b hb
      obtain ⟨z,hz,hxz,hyz⟩ := hdir (b 0) (b 1) hb.1 hb.2
      exact ⟨fun _ => z,hz,hxz,hyz⟩

theorem DegreeIdeal.of_lower_sup_closed (P : ClassicalDegree → Prop)
    (hne : ∃ x, P x) (hlo : ∀ x y, x ≤ y → P y → P x)
    (hsup : ∀ x y, P x → P y → P (x ⊔ y)) : DegreeIdeal P :=
  ⟨hne,hlo,fun x y hx hy => ⟨x ⊔ y,hsup x y hx hy,le_sup_left,le_sup_right⟩⟩


end TuringJump.OrderLanguage
