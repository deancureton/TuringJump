module

public import TuringJump.OrderLanguage.ComputationTerms

/-! # Pure-order equality tests for finite computation terms -/

@[expose] public section

namespace TuringJump.OrderLanguage.ComputationTerm
open FirstOrder FirstOrder.Language

noncomputable def equation {σ α β : Type} (z : α)
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (t u : ComputationTerm σ β) : Language.order.Formula (α ⊕ β) :=
  (((graph z f p t) ⊓ (graph z f p u)).relabel
    (Sum.elim (fun a => Sum.inl (Sum.inl a))
      (Sum.elim (fun b => Sum.inl (Sum.inr b)) (fun _ => Sum.inr ())))).iExs Unit

private theorem equation_valuation {α β : Type} {M : Type*}
    (w : α → M) (v : β → M) (a : Unit → M) :
    Sum.elim (Sum.elim w v) a ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b))
        (Sum.elim (fun b => Sum.inl (Sum.inr b)) (fun _ : Unit => Sum.inr ())) =
      Sum.elim w (Sum.elim v (fun _ : Unit => a ())) := by
  funext x
  rcases x with x | (x | x) <;> rfl

theorem realize_equation_on {σ α β : Type} {M : Type*} [Language.order.Structure M]
    (z : α) (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (F : σ → ℕ → ℕ) (P : ℕ → ℕ → ℕ)
    (hf : ∀ s a, (f s).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = E (b i)) ∧ b 1 = F s (b 0))
    (hp : ∀ a, p.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, a i = E (b i)) ∧ b 2 = P (b 0) (b 1))
    (t u : ComputationTerm σ β) (v : β → ℕ) :
    (equation z f p t u).Realize (Sum.elim w (E ∘ v)) ↔
      eval 0 F P v t = eval 0 F P v u := by
  simp only [equation,Formula.realize_iExs,Formula.realize_relabel,
    Formula.realize_inf,equation_valuation,
    realize_graph_on z f p w E hE hz F P hf hp]
  constructor
  · rintro ⟨a,ha,hb⟩
    exact hE (ha.symm.trans hb)
  · intro h
    exact ⟨fun _ => E (eval 0 F P v t),rfl,congrArg E h⟩

/-- Universal number quantification becomes ordinary degree quantification,
guarded by the recognized number domain. -/
noncomputable def allEquation {σ α β : Type} [Finite β] (z : α)
    (d : Language.order.Formula (α ⊕ Unit))
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (t u : ComputationTerm σ β) : Language.order.Formula α :=
  ((Formula.iInf fun b : β =>
    d.relabel (Sum.elim Sum.inl (fun _ => Sum.inr b))).imp
    (equation z f p t u)).iAlls β

private theorem domain_valuation {α β : Type} {M : Type*}
    (w : α → M) (v : β → M) (b : β) :
    Sum.elim w v ∘ Sum.elim Sum.inl (fun _ : Unit => Sum.inr b) =
      Sum.elim w (fun _ : Unit => v b) := by
  funext x
  cases x <;> rfl

theorem realize_allEquation_on {σ α β : Type} {M : Type*} [Finite β] [Language.order.Structure M]
    (z : α) (d : Language.order.Formula (α ⊕ Unit))
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (hd : ∀ y, d.Realize (Sum.elim w (fun _ => y)) ↔ ∃ n, y = E n)
    (F : σ → ℕ → ℕ) (P : ℕ → ℕ → ℕ)
    (hf : ∀ s a, (f s).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = E (b i)) ∧ b 1 = F s (b 0))
    (hp : ∀ a, p.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, a i = E (b i)) ∧ b 2 = P (b 0) (b 1))
    (t u : ComputationTerm σ β) :
    (allEquation z d f p t u).Realize w ↔
      ∀ v : β → ℕ, eval 0 F P v t = eval 0 F P v u := by
  classical
  simp only [allEquation,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iInf,Formula.realize_relabel,domain_valuation,hd]
  constructor
  · intro h v
    exact (realize_equation_on z f p w E hE hz F P hf hp t u v).mp
      (h (E ∘ v) (fun b => ⟨v b,rfl⟩))
  · intro h v hv
    choose n hn using hv
    have he : v = E ∘ n := funext hn
    subst v
    exact (realize_equation_on z f p w E hE hz F P hf hp t u n).mpr (h n)

end TuringJump.OrderLanguage.ComputationTerm
