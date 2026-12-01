module

public import TuringJump.Coding.Abstract.NaturalFunctions

/-! Soundness of the existing finite primitive graph formula in arbitrary represented
membership structures. Graph existence and builtin realization remain separate. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode Coding.AbstractDefinableGraphs

private theorem lift_valuation {M : Type*} {α β q : Type} (w : α → M)
    (a : β → M) (v : q → M) :
    Sum.elim (Sum.elim w a) v ∘ Sum.map Sum.inl id = Sum.elim w v := by
  funext i
  cases i <;> rfl

/-- Literal slot validity extracts the functions; the finite equations force the result.
There is no premise asserting correctness of a supplied assignment or graph completeness. -/
theorem realize_primitiveEvaluationFormula_sound {M : Type*}
    [membershipLanguage.Structure M] (R : M → M → Prop)
    (hR : ∀ a : Fin 2 → M,
      Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    {α : Type} (c : Coding.PrimitiveCode) (ω z : α)
    (builtin : Fin 4 → membershipLanguage.Formula (α ⊕ Fin 2))
    (pairing : membershipLanguage.Formula (α ⊕ Fin 3)) (x y : α)
    (w : α → M) (E : ℕ → M) (hE : Function.Injective E)
    (hdom : ∀ a, R a (w ω) ↔ ∃ n, a = E n) (hz : w z = E 0)
    (g : ℕ → ℕ)
    (hb : ∀ i a, (builtin i).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = E (b j)) ∧
        b 1 = semanticAssignment .zero g (fun _ _ => 0) (Sum.inr i) (b 0))
    (hp : ∀ a, pairing.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, a j = E (b j)) ∧ b 2 = Nat.pair (b 0) (b 1)) :
    (primitiveEvaluationFormula c ω z builtin pairing x y).Realize w →
      ∃ m n, w x = E m ∧ w y = E n ∧ n = eval g c m := by
  let Γ := α ⊕ Slots c
  let unary : UnarySymbols c → membershipLanguage.Formula (Γ ⊕ Fin 2) :=
    Sum.elim
      (fun i => graphTemplate (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr i))
        (Sum.inr 0) (Sum.inr 1))
      (fun i => (builtin i).relabel (Sum.map Sum.inl id))
  let dom : membershipLanguage.Formula (Γ ⊕ Unit) :=
    memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω))
  let pair : membershipLanguage.Formula (Γ ⊕ Fin 3) := pairing.relabel (Sum.map Sum.inl id)
  have hd (q : Slots c → M) (a : M) :
      dom.Realize (Sum.elim (Sum.elim w q) (fun _ => a)) ↔ ∃ n, a = E n := by
    rw [Models.memFormula_semantics hR]
    exact hdom a
  have hup (q : Slots c → M) (F : Assignment c)
      (hF : ∀ i n m, SelectionR R (q i) (E n) (E m) ↔ m = F i n) :
      ∀ s a, (unary s).Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 2 → ℕ, (∀ j, a j = E (b j)) ∧
          b 1 = semanticAssignment c g F s (b 0) := by
    intro s a
    cases s with
    | inl i =>
      exact Coding.AbstractNaturalFunctions.graphTemplate_vector hR
        (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr i)) (Sum.elim w q) E a hdom (F i) (hF i)
    | inr i =>
      simp only [unary,Sum.elim_inr,Formula.realize_relabel]
      rw [lift_valuation w q a]
      exact hb i a
  have hpair (q : Slots c → M) :
      ∀ a, pair.Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 3 → ℕ, (∀ j, a j = E (b j)) ∧ b 2 = Nat.pair (b 0) (b 1) := by
    intro a
    simp only [pair,Formula.realize_relabel]
    rw [lift_valuation w q a]
    exact hp a
  simp only [primitiveEvaluationFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf]
  rintro ⟨q,⟨hvalid,heq⟩,hout⟩
  have hv (i : Slots c) : ∃ f : ℕ → ℕ,
      ∀ n m, SelectionR R (q i) (E n) (E m) ↔ m = f n :=
    Coding.AbstractNaturalFunctions.functionGraphFormula_recognize hR
      (Sum.inl ω) (Sum.inr i) (Sum.elim w q) E hE hdom (hvalid i)
  choose F hF using hv
  have hEq : Equations c g F :=
    (OrderLanguage.realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair
      (Sum.elim w q) E hE hz (hd q) g F (hup q F hF) (hpair q)).mp heq
  have ho := (Coding.AbstractNaturalFunctions.graphTemplate_semantics hR _ _ _ _ _).mp hout
  change R (w x) (w ω) ∧ R (w y) (w ω) ∧
    SelectionR R (q (outputSlot c)) (w x) (w y) at ho
  obtain ⟨m,hm⟩ := (hdom (w x)).mp ho.1
  obtain ⟨n,hn⟩ := (hdom (w y)).mp ho.2.1
  have hnm := (hF (outputSlot c) m n).mp (by rw [← hm,← hn]; exact ho.2.2)
  refine ⟨m,n,hm,hn,hnm.trans ?_⟩
  exact congrFun ((outputSlot_apply c F).trans (output_eq_eval c g F hEq)) m

end TuringJump.Models
