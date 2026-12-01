module

public import TuringJump.OrderLanguage.ArithmeticFormula

/-! # Finite graph composition syntax for computation equations -/

@[expose] public section

namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language

/-- Terms use only variables, a zero, unary function slots and pairing. -/
inductive ComputationTerm (σ β : Type)
  | var : β → ComputationTerm σ β
  | zero : ComputationTerm σ β
  | unary : σ → ComputationTerm σ β → ComputationTerm σ β
  | pair : ComputationTerm σ β → ComputationTerm σ β → ComputationTerm σ β

namespace ComputationTerm

def eval {σ β : Type} {M : Type*} (z : M) (f : σ → M → M) (p : M → M → M)
    (v : β → M) : ComputationTerm σ β → M
  | var b => v b
  | zero => z
  | unary s t => f s (eval z f p v t)
  | pair t u => p (eval z f p v t) (eval z f p v u)

/-- Compile term graphs using finite pure-order formulas for its operation
graphs. Each internal node binds only its immediate argument values. -/
noncomputable def graph {σ α β : Type} (z : α)
    (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3)) :
    ComputationTerm σ β → Language.order.Formula (α ⊕ (β ⊕ Unit))
  | var b => (Term.var (Sum.inr (Sum.inl b))).equal (Term.var (Sum.inr (Sum.inr ())))
  | zero => (Term.var (Sum.inl z)).equal (Term.var (Sum.inr (Sum.inr ())))
  | unary s t =>
    let lift : (α ⊕ (β ⊕ Unit)) → ((α ⊕ (β ⊕ Unit)) ⊕ Unit) :=
      Sum.elim (fun a => Sum.inl (Sum.inl a))
        (Sum.elim (fun b => Sum.inl (Sum.inr (Sum.inl b))) (fun _ => Sum.inr ()))
    let op : (α ⊕ Fin 2) → ((α ⊕ (β ⊕ Unit)) ⊕ Unit) :=
      Sum.elim (fun a => Sum.inl (Sum.inl a))
        (fun i => if i = 0 then Sum.inr () else Sum.inl (Sum.inr (Sum.inr ())))
    ((graph z f p t).relabel lift ⊓ (f s).relabel op).iExs Unit
  | pair t u =>
    let lift (i : Fin 2) : (α ⊕ (β ⊕ Unit)) → ((α ⊕ (β ⊕ Unit)) ⊕ Fin 2) :=
      Sum.elim (fun a => Sum.inl (Sum.inl a))
        (Sum.elim (fun b => Sum.inl (Sum.inr (Sum.inl b))) (fun _ => Sum.inr i))
    let op : (α ⊕ Fin 3) → ((α ⊕ (β ⊕ Unit)) ⊕ Fin 2) :=
      Sum.elim (fun a => Sum.inl (Sum.inl a))
        (fun i => if i = 0 then Sum.inr 0 else if i = 1 then Sum.inr 1
          else Sum.inl (Sum.inr (Sum.inr ())))
    (((graph z f p t).relabel (lift 0) ⊓
      (graph z f p u).relabel (lift 1)) ⊓ p.relabel op).iExs (Fin 2)

private theorem argument_valuation {α β q : Type} {M : Type*}
    (w : α → M) (v : β → M) (y : M) (a : q → M) (i : q) :
    Sum.elim (Sum.elim w (Sum.elim v (fun _ : Unit => y))) a ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b))
        (Sum.elim (fun b => Sum.inl (Sum.inr (Sum.inl b))) (fun _ : Unit => Sum.inr i)) =
      Sum.elim w (Sum.elim v (fun _ : Unit => a i)) := by
  funext x
  rcases x with x | (x | x) <;> rfl

private theorem unary_valuation {α β : Type} {M : Type*}
    (w : α → M) (v : β → M) (y : M) (a : Unit → M) :
    Sum.elim (Sum.elim w (Sum.elim v (fun _ : Unit => y))) a ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b))
        (fun i : Fin 2 => if i = 0 then Sum.inr () else Sum.inl (Sum.inr (Sum.inr ()))) =
      Sum.elim w ![a (),y] := by
  funext x
  rcases x with x | x
  · rfl
  · fin_cases x <;> rfl

private theorem pair_valuation {α β : Type} {M : Type*}
    (w : α → M) (v : β → M) (y : M) (a : Fin 2 → M) :
    Sum.elim (Sum.elim w (Sum.elim v (fun _ : Unit => y))) a ∘
      Sum.elim (fun b => Sum.inl (Sum.inl b))
        (fun i : Fin 3 => if i = 0 then Sum.inr 0 else if i = 1 then Sum.inr 1
          else Sum.inl (Sum.inr (Sum.inr ()))) =
      Sum.elim w ![a 0,a 1,y] := by
  funext x
  rcases x with x | x
  · rfl
  · fin_cases x <;> rfl


/-- Restricted graph interpretation: all intermediate values are forced into
the actual countable number presentation. No total operation on all degrees
is assumed. -/
theorem realize_graph_on {σ α β : Type} {M : Type*} [Language.order.Structure M]
    (z : α) (f : σ → Language.order.Formula (α ⊕ Fin 2))
    (p : Language.order.Formula (α ⊕ Fin 3))
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E) (hz : w z = E 0)
    (F : σ → ℕ → ℕ) (P : ℕ → ℕ → ℕ)
    (hf : ∀ s a, (f s).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = E (b i)) ∧ b 1 = F s (b 0))
    (hp : ∀ a, p.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ i, a i = E (b i)) ∧ b 2 = P (b 0) (b 1))
    (t : ComputationTerm σ β) (v : β → ℕ) (y : M) :
    (graph z f p t).Realize (Sum.elim w (Sum.elim (E ∘ v) (fun _ => y))) ↔
      y = E (eval 0 F P v t) := by
  induction t generalizing y with
  | var b => simp [graph,eval,eq_comm]
  | zero => simp [graph,eval,hz,eq_comm]
  | unary s t ih =>
    simp only [graph,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      argument_valuation,unary_valuation]
    constructor
    · rintro ⟨a,ha,hb⟩
      have he := (ih (a ())).mp ha
      obtain ⟨b,hb,hout⟩ := (hf s ![a (),y]).mp hb
      have hin : b 0 = eval 0 F P v t := hE ((hb 0).symm.trans he)
      exact (hb 1).trans (congrArg E (hout.trans (congrArg (F s) hin)))
    · intro h
      refine ⟨fun _ => E (eval 0 F P v t),(ih _).mpr rfl,?_⟩
      apply (hf s ![E (eval 0 F P v t),y]).mpr
      refine ⟨![eval 0 F P v t,F s (eval 0 F P v t)],?_,rfl⟩
      intro i
      fin_cases i
      · rfl
      · exact h
  | pair t u iht ihu =>
    simp only [graph,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
      argument_valuation,pair_valuation]
    constructor
    · rintro ⟨a,⟨ha,hb⟩,hc⟩
      have he := (iht (a 0)).mp ha
      have hj := (ihu (a 1)).mp hb
      obtain ⟨b,hb,hout⟩ := (hp ![a 0,a 1,y]).mp hc
      have hi : b 0 = eval 0 F P v t := hE ((hb 0).symm.trans he)
      have hk : b 1 = eval 0 F P v u := hE ((hb 1).symm.trans hj)
      exact (hb 2).trans (congrArg E (by rw [hout,hi,hk]; rfl))
    · intro h
      refine ⟨![E (eval 0 F P v t),E (eval 0 F P v u)],⟨(iht _).mpr rfl,(ihu _).mpr rfl⟩,?_⟩
      apply (hp ![E (eval 0 F P v t),E (eval 0 F P v u),y]).mpr
      refine ⟨![eval 0 F P v t,eval 0 F P v u,P (eval 0 F P v t) (eval 0 F P v u)],?_,rfl⟩
      intro i
      fin_cases i
      · rfl
      · rfl
      · exact h

end ComputationTerm
end TuringJump.OrderLanguage
