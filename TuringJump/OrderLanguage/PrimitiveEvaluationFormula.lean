module

public import TuringJump.OrderLanguage.PrimitiveEquationsFormula
public import TuringJump.OrderLanguage.FunctionFormula

/-! # Binding the finite function graphs of a primitive computation -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode

abbrev ProgramGraphVariables (c : Coding.PrimitiveCode) := Slots c × RelationParams 2

/-- The program's internal function graphs are bound degree variables. The
external signature contains only the given arithmetic/oracle templates. -/
noncomputable def primitiveEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (z : α) (d : RelationParams 1 → α)
    (builtin : Fin 4 → Language.order.Formula (α ⊕ Fin 2))
    (pairing : Language.order.Formula (α ⊕ Fin 3)) (x y : α) :
    Language.order.Formula α := by
  let Γ := α ⊕ ProgramGraphVariables c
  let dc : RelationParams 1 → Γ := Sum.inl ∘ d
  let slot (i : Slots c) : RelationParams 2 → Γ := fun j => Sum.inr (i,j)
  let unary : UnarySymbols c → Language.order.Formula (Γ ⊕ Fin 2) :=
    Sum.elim
      (fun i => normalizedBinaryFormula (Sum.inl ∘ dc)
        (Sum.inl ∘ slot i) (Sum.inr 0) (Sum.inr 1))
      (fun i => (builtin i).relabel (Sum.map Sum.inl id))
  let dom : Language.order.Formula (Γ ⊕ Unit) :=
    decodedUnaryFormula (Sum.inl ∘ dc) (Sum.inr ())
  let pair : Language.order.Formula (Γ ⊕ Fin 3) :=
    pairing.relabel (Sum.map Sum.inl id)
  let valid : Language.order.Formula Γ :=
    Formula.iInf (fun i : Slots c => functionAxiomsFormula dc (slot i))
  let equations := primitiveEquationsFormula c (Sum.inl z) dom unary pair
  let result := normalizedBinaryFormula dc (slot (outputSlot c)) (Sum.inl x) (Sum.inl y)
  exact ((valid ⊓ equations) ⊓ result).iExs (ProgramGraphVariables c)

private theorem normalized_vector (domain : RelationCode 1) (p : RelationCode 2)
    (E : ℕ ≃ DecodedDomain domain) (f : ℕ → ℕ)
    (hf : ∀ m n, decodedBinary p (E m).1 (E n).1 ↔ n = f m)
    (a : Fin 2 → ClassicalDegree) :
    normalizedBinary domain p (a 0) (a 1) ↔
      ∃ b : Fin 2 → ℕ, (∀ i, a i = (E (b i)).1) ∧ b 1 = f (b 0) := by
  rw [normalizedBinary_iff domain p E f hf]
  constructor
  · rintro ⟨m,n,hm,hn,he⟩
    refine ⟨![m,n],?_,he⟩
    intro i
    fin_cases i <;> assumption
  · rintro ⟨b,hb,he⟩
    exact ⟨b 0,b 1,hb 0,hb 1,he⟩

private theorem domain_range (domain : RelationCode 1) (E : ℕ ≃ DecodedDomain domain)
    (y : ClassicalDegree) :
    decodedUnary domain y ↔ ∃ n, y = (E n).1 := by
  constructor
  · intro hy
    exact ⟨E.symm ⟨y,hy⟩,(congrArg Subtype.val (E.apply_symm_apply ⟨y,hy⟩)).symm⟩
  · rintro ⟨n,rfl⟩
    exact (E n).2

private theorem realize_domain {α : Type} (d : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula d x).Realize w ↔ decodedUnary (w ∘ d) (w x) := by
  simp only [decodedUnaryFormula,Formula.realize_relabel,decodedUnary,decodedRelation]
  have h : w ∘ Sum.elim (fun _ : Fin 1 => x) d =
      Sum.elim (fun _ => w x) (w ∘ d) := by
    funext i
    cases i <;> rfl
  rw [h]

private theorem lift_valuation {α β q M : Type} (w : α → M) (a : β → M) (v : q → M) :
    Sum.elim (Sum.elim w a) v ∘ Sum.map Sum.inl id = Sum.elim w v := by
  funext i
  cases i <;> rfl

theorem realize_primitiveEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (z : α) (d : RelationParams 1 → α)
    (builtin : Fin 4 → Language.order.Formula (α ⊕ Fin 2))
    (pairing : Language.order.Formula (α ⊕ Fin 3)) (x y : α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : w z = (E 0).1) (g : ℕ → ℕ)
    (hb : ∀ i a, (builtin i).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = (E (b j)).1) ∧
        b 1 = semanticAssignment .zero g (fun _ _ => 0) (Sum.inr i) (b 0))
    (hp : ∀ a, pairing.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, a j = (E (b j)).1) ∧ b 2 = Nat.pair (b 0) (b 1)) :
    (primitiveEvaluationFormula c z d builtin pairing x y).Realize w ↔
      ∃ m n, w x = (E m).1 ∧ w y = (E n).1 ∧ n = PrimitiveCode.eval g c m := by
  let Γ := α ⊕ ProgramGraphVariables c
  let dc : RelationParams 1 → Γ := Sum.inl ∘ d
  let slot (i : Slots c) : RelationParams 2 → Γ := fun j => Sum.inr (i,j)
  let unary : UnarySymbols c → Language.order.Formula (Γ ⊕ Fin 2) :=
    Sum.elim
      (fun i => normalizedBinaryFormula (Sum.inl ∘ dc)
        (Sum.inl ∘ slot i) (Sum.inr 0) (Sum.inr 1))
      (fun i => (builtin i).relabel (Sum.map Sum.inl id))
  let dom : Language.order.Formula (Γ ⊕ Unit) :=
    decodedUnaryFormula (Sum.inl ∘ dc) (Sum.inr ())
  let pair : Language.order.Formula (Γ ⊕ Fin 3) :=
    pairing.relabel (Sum.map Sum.inl id)
  have hi : Function.Injective (fun n => (E n).1) :=
    fun _ _ h => E.injective (Subtype.ext h)
  have hd (q : ProgramGraphVariables c → ClassicalDegree) (a : ClassicalDegree) :
      dom.Realize (Sum.elim (Sum.elim w q) (fun _ => a)) ↔ ∃ n, a = (E n).1 := by
    rw [realize_domain]
    exact domain_range (w ∘ d) E a
  have hup (q : ProgramGraphVariables c → ClassicalDegree) (F : Assignment c)
      (hF : ∀ i m n, decodedBinary (fun j => q (i,j)) (E m).1 (E n).1 ↔ n = F i m) :
      ∀ s a, (unary s).Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 2 → ℕ, (∀ j, a j = (E (b j)).1) ∧
          b 1 = semanticAssignment c g F s (b 0) := by
    intro s a
    cases s with
    | inl i =>
      simp only [unary,Sum.elim_inl,realize_normalizedBinaryFormula]
      exact normalized_vector (w ∘ d) (fun j => q (i,j)) E (F i) (hF i) a
    | inr i =>
      simp only [unary,Sum.elim_inr,Formula.realize_relabel]
      rw [lift_valuation w q a]
      exact hb i a
  have hpair (q : ProgramGraphVariables c → ClassicalDegree) :
      ∀ a, pair.Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 3 → ℕ, (∀ j, a j = (E (b j)).1) ∧ b 2 = Nat.pair (b 0) (b 1) := by
    intro a
    simp only [pair,Formula.realize_relabel]
    rw [lift_valuation w q a]
    exact hp a
  simp only [primitiveEvaluationFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_iInf,realize_functionAxiomsFormula,realize_normalizedBinaryFormula]
  constructor
  · rintro ⟨q,⟨hvalid,heq⟩,hout⟩
    have hv : ∀ i, FunctionAxioms (w ∘ d) (fun j => q (i,j)) := hvalid
    choose F hF using fun i => exists_function_of_axioms (w ∘ d) (fun j => q (i,j)) E (hv i)
    have hEq : Equations c g F :=
      (realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair (Sum.elim w q)
        (fun n => (E n).1) hi hz (hd q) g F (hup q F hF) (hpair q)).mp heq
    have ho := (normalizedBinary_iff (w ∘ d) (fun j => q (outputSlot c,j)) E
      (F (outputSlot c)) (hF (outputSlot c)) (w x) (w y)).mp hout
    obtain ⟨m,n,hx,hy,hn⟩ := ho
    refine ⟨m,n,hx,hy,hn.trans ?_⟩
    exact congrFun ((outputSlot_apply c F).trans (output_eq_eval c g F hEq)) m
  · rintro ⟨m,n,hx,hy,hn⟩
    let F := canonicalAssignment c g
    choose p hpF using fun i => exists_function_code (w ∘ d) E (F i)
    let q : ProgramGraphVariables c → ClassicalDegree := fun v => p v.1 v.2
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · exact fun i => (hpF i).1
    · exact (realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair (Sum.elim w q)
        (fun n => (E n).1) hi hz (hd q) g F
        (hup q F (fun i => (hpF i).2)) (hpair q)).mpr (canonicalAssignment_equations c g)
    · apply (normalizedBinary_iff (w ∘ d) (p (outputSlot c)) E
        (F (outputSlot c)) (hpF (outputSlot c)).2 (w x) (w y)).mpr
      refine ⟨m,n,hx,hy,hn.trans ?_⟩
      exact (congrFun ((outputSlot_apply c F).trans (output_canonicalAssignment c g)) m).symm

end TuringJump.OrderLanguage
