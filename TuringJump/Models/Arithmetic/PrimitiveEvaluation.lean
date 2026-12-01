module

public import TuringJump.Models.Arithmetic.FunctionGraphs
public import TuringJump.OrderLanguage.PrimitiveEquationsFormula

/-! # Actual primitive oracle computation in membership syntax

Canonical function graphs are constructed in the ambient universe. Correctness
in elementary submodels is subsequently inherited by elementarity; it never
assumes that a countable model contains every external function graph.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
open Coding.PrimitiveCode

noncomputable def primitiveEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (ω z : α)
    (builtin : Fin 4 → membershipLanguage.Formula (α ⊕ Fin 2))
    (pairing : membershipLanguage.Formula (α ⊕ Fin 3)) (x y : α) :
    membershipLanguage.Formula α := by
  let Γ := α ⊕ Slots c
  let unary : UnarySymbols c → membershipLanguage.Formula (Γ ⊕ Fin 2) :=
    Sum.elim
      (fun i => graphTemplate (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr i))
        (Sum.inr 0) (Sum.inr 1))
      (fun i => (builtin i).relabel (Sum.map Sum.inl id))
  let dom : membershipLanguage.Formula (Γ ⊕ Unit) :=
    memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω))
  let pair : membershipLanguage.Formula (Γ ⊕ Fin 3) := pairing.relabel (Sum.map Sum.inl id)
  let valid : membershipLanguage.Formula Γ :=
    Formula.iInf (fun i : Slots c => functionGraphFormula (Sum.inl ω) (Sum.inr i))
  let equations := OrderLanguage.primitiveEquationsFormula c (Sum.inl z) dom unary pair
  let result := graphTemplate (Sum.inl ω) (Sum.inr (outputSlot c)) (Sum.inl x) (Sum.inl y)
  exact ((valid ⊓ equations) ⊓ result).iExs (Slots c)

private theorem graph_vector (g : SetUniverse) (f : ℕ → ℕ)
    (hf : ∀ n m, ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈ g.value ↔ m = f n)
    (a : Fin 2 → SetUniverse) :
    ((a 0).value ∈ omega.value ∧ (a 1).value ∈ omega.value ∧
      ZFSet.pair (a 0).value (a 1).value ∈ g.value) ↔
    ∃ b : Fin 2 → ℕ, (∀ j, a j = finiteOrdinal (b j)) ∧ b 1 = f (b 0) := by
  constructor
  · rintro ⟨h0,h1,hg⟩
    obtain ⟨n,hn⟩ := (mem_omega_iff (a 0)).mp h0
    obtain ⟨m,hm⟩ := (mem_omega_iff (a 1)).mp h1
    refine ⟨![n,m],?_,?_⟩
    · intro j
      fin_cases j
      · exact hn.symm
      · exact hm.symm
    · exact (hf n m).mp (by rw [hn,hm]; exact hg)
  · rintro ⟨b,hb,he⟩
    rw [hb 0,hb 1]
    exact ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(hf _ _).mpr he⟩

private theorem lift_valuation {α β q : Type} (w : α → SetUniverse)
    (a : β → SetUniverse) (v : q → SetUniverse) :
    Sum.elim (Sum.elim w a) v ∘ Sum.map Sum.inl id = Sum.elim w v := by
  funext i
  cases i <;> rfl

theorem realize_primitiveEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (ω z : α)
    (builtin : Fin 4 → membershipLanguage.Formula (α ⊕ Fin 2))
    (pairing : membershipLanguage.Formula (α ⊕ Fin 3)) (x y : α)
    (w : α → SetUniverse) (hω : w ω = omega) (hz : w z = finiteOrdinal 0)
    (g : ℕ → ℕ)
    (hb : ∀ i a, (builtin i).Realize (Sum.elim w a) ↔
      ∃ b : Fin 2 → ℕ, (∀ j, a j = finiteOrdinal (b j)) ∧
        b 1 = semanticAssignment .zero g (fun _ _ => 0) (Sum.inr i) (b 0))
    (hp : ∀ a, pairing.Realize (Sum.elim w a) ↔
      ∃ b : Fin 3 → ℕ, (∀ j, a j = finiteOrdinal (b j)) ∧ b 2 = Nat.pair (b 0) (b 1)) :
    (primitiveEvaluationFormula c ω z builtin pairing x y).Realize w ↔
      ∃ m n, w x = finiteOrdinal m ∧ w y = finiteOrdinal n ∧ n = eval g c m := by
  let Γ := α ⊕ Slots c
  let unary : UnarySymbols c → membershipLanguage.Formula (Γ ⊕ Fin 2) :=
    Sum.elim
      (fun i => graphTemplate (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr i))
        (Sum.inr 0) (Sum.inr 1))
      (fun i => (builtin i).relabel (Sum.map Sum.inl id))
  let dom : membershipLanguage.Formula (Γ ⊕ Unit) :=
    memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω))
  let pair : membershipLanguage.Formula (Γ ⊕ Fin 3) := pairing.relabel (Sum.map Sum.inl id)
  have hd (q : Slots c → SetUniverse) (a : SetUniverse) :
      dom.Realize (Sum.elim (Sum.elim w q) (fun _ => a)) ↔ ∃ n, a = finiteOrdinal n := by
    rw [realize_memFormula]
    change a.value ∈ (w ω).value ↔ _
    rw [hω]
    simpa only [eq_comm] using mem_omega_iff a
  have hup (q : Slots c → SetUniverse) (F : Assignment c)
      (hF : ∀ i n m, ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈
        (q i).value ↔ m = F i n) :
      ∀ s a, (unary s).Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 2 → ℕ, (∀ j, a j = finiteOrdinal (b j)) ∧
          b 1 = semanticAssignment c g F s (b 0) := by
    intro s a
    cases s with
    | inl i =>
      simp only [unary,Sum.elim_inl,realize_graphTemplate]
      change ((a 0).value ∈ (w ω).value ∧ (a 1).value ∈ (w ω).value ∧
        ZFSet.pair (a 0).value (a 1).value ∈ (q i).value) ↔ _
      rw [hω]
      exact graph_vector (q i) (F i) (hF i) a
    | inr i =>
      simp only [unary,Sum.elim_inr,Formula.realize_relabel]
      rw [lift_valuation w q a]
      exact hb i a
  have hpair (q : Slots c → SetUniverse) :
      ∀ a, pair.Realize (Sum.elim (Sum.elim w q) a) ↔
        ∃ b : Fin 3 → ℕ, (∀ j, a j = finiteOrdinal (b j)) ∧ b 2 = Nat.pair (b 0) (b 1) := by
    intro a
    simp only [pair,Formula.realize_relabel]
    rw [lift_valuation w q a]
    exact hp a
  simp only [primitiveEvaluationFormula,Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf]
  constructor
  · rintro ⟨q,⟨hvalid,heq⟩,hout⟩
    have hv (i) : ∀ x : SetUniverse, x.value ∈ omega.value → ∃! y : SetUniverse,
        y.value ∈ omega.value ∧ ZFSet.pair x.value y.value ∈ (q i).value := by
      have hi := (realize_functionGraphFormula _ _ _).mp (hvalid i)
      change ∀ x : SetUniverse, x.value ∈ (w ω).value → ∃! y : SetUniverse,
        y.value ∈ (w ω).value ∧ ZFSet.pair x.value y.value ∈ (q i).value at hi
      rwa [hω] at hi
    choose F hF using fun i => functionGraph_recognize (q i) (hv i)
    have hEq : Equations c g F :=
      (OrderLanguage.realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair
        (Sum.elim w q) finiteOrdinal finiteOrdinal_injective hz (hd q) g F
        (hup q F hF) (hpair q)).mp heq
    have ho := (realize_graphTemplate _ _ _ _ _).mp hout
    change (w x).value ∈ (w ω).value ∧ (w y).value ∈ (w ω).value ∧
      ZFSet.pair (w x).value (w y).value ∈ (q (outputSlot c)).value at ho
    rw [hω] at ho
    obtain ⟨m,hm⟩ := (mem_omega_iff (w x)).mp ho.1
    obtain ⟨n,hn⟩ := (mem_omega_iff (w y)).mp ho.2.1
    have hnm := (hF (outputSlot c) m n).mp (by rw [hm,hn]; exact ho.2.2)
    refine ⟨m,n,hm.symm,hn.symm,hnm.trans ?_⟩
    exact congrFun ((outputSlot_apply c F).trans (output_eq_eval c g F hEq)) m
  · rintro ⟨m,n,hx,hy,hn⟩
    let F := canonicalAssignment c g
    let q : Slots c → SetUniverse := fun i => ⟨naturalFunctionGraph (F i)⟩
    have hF (i n m) : ZFSet.pair (finiteOrdinal n).value (finiteOrdinal m).value ∈
        (q i).value ↔ m = F i n := mem_naturalFunctionGraph _ _ _
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro i
      apply (realize_functionGraphFormula _ _ _).mpr
      change ∀ x : SetUniverse, x.value ∈ (w ω).value → ∃! y : SetUniverse,
        y.value ∈ (w ω).value ∧ ZFSet.pair x.value y.value ∈ (q i).value
      rw [hω]
      exact naturalFunctionGraph_valid (F i)
    · exact (OrderLanguage.realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair
        (Sum.elim w q) finiteOrdinal finiteOrdinal_injective hz (hd q) g F
        (hup q F hF) (hpair q)).mpr (canonicalAssignment_equations c g)
    · apply (realize_graphTemplate _ _ _ _ _).mpr
      change (w x).value ∈ (w ω).value ∧ (w y).value ∈ (w ω).value ∧
        ZFSet.pair (w x).value (w y).value ∈ (q (outputSlot c)).value
      rw [hω,hx,hy]
      refine ⟨finiteOrdinal_mem_omega _,finiteOrdinal_mem_omega _,(hF _ _ _).mpr ?_⟩
      exact hn.trans (congrFun
        ((outputSlot_apply c F).trans (output_canonicalAssignment c g)) m).symm

end TuringJump.Models
