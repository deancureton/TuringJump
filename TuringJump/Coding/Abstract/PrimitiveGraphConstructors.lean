module

public import TuringJump.Coding.Abstract.ComputationOperations
public import TuringJump.Coding.Arithmetic.FormulaContext

/-! # Actual nonrecursive primitive graph constructors in arbitrary standard models -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models AbstractDefinableGraphs
open Coding.PrimitiveCode

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Collect an original definable numeric function using the actual replacement schema. The scalar
specification is proved by each constructor below. -/
theorem exists_graph_of_numeric_formula (hmodel : ℕ ⊨ membershipTheory)
    {n : ℕ} (φ : membershipLanguage.Formula (Fin (n+1) ⊕ Fin 2))
    (w : Fin (n+1) → ℕ) {z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w 0) z f) (F : ℕ → ℕ)
    (hφ : ∀ i j, φ.Realize (Sum.elim w ![f i,f j]) ↔ j = F i) :
    ∃ g, (∀ i j, SelectionR R g (f i) (f j) ↔ j = F i) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![w 0,g] := by
  have hfn (i) : R (f i) (w 0) := (h.2.2.2.2.2 _).mpr ⟨i,rfl⟩
  have hfun : ∀ x, R x (w 0) → ∃! y, R y (w 0) ∧ φ.Realize (Sum.elim w ![x,y]) := by
    intro x hx
    obtain ⟨i,rfl⟩ := (h.2.2.2.2.2 x).mp hx
    refine ⟨f (F i),⟨hfn _,(hφ i _).mpr rfl⟩,?_⟩
    rintro y ⟨hy,hvalue⟩
    obtain ⟨j,rfl⟩ := (h.2.2.2.2.2 y).mp hy
    exact congrArg f ((hφ i j).mp hvalue)
  obtain ⟨g,hg,_,hvalid⟩ := exists_definableGraph hR hmodel φ w hfun
  refine ⟨g,?_,hvalid⟩
  intro i j
  exact (hg _ _).trans (by simp only [hfn,true_and,hφ])

set_option linter.concreteInstances false in
/-- Actual zero graph, including the empty-set object for its value. -/
theorem exists_zero_graph (hmodel : ℕ ⊨ membershipTheory) {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f) :
    ∃ g, (∀ i j, SelectionR R g (f i) (f j) ↔ j = 0) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![ω,g] := by
  let φ : membershipLanguage.Formula (Fin 2 ⊕ Fin 2) :=
    (Term.var (Sum.inr 1)).equal (Term.var (Sum.inl 1))
  apply exists_graph_of_numeric_formula R hR hmodel φ ![ω,z] h (fun _ => 0)
  intro i j
  simp only [φ,Formula.realize_equal,Term.realize_var,Sum.elim_inr,Sum.elim_inl,
    Matrix.cons_val_one]
  rw [← h.2.2.1]
  exact h.2.2.2.1.eq_iff

set_option linter.concreteInstances false in
/-- Actual graphs of successor, projections and both oracle bits, from the
literal arithmetic data. No external-function closure is assumed. -/
theorem exists_builtin_graph (hmodel : ℕ ⊨ membershipTheory) {n : ℕ}
    (z a m Y : Fin (n+1)) (w : Fin (n+1) → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w 0) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula 0 z a m).Realize w)
    (i : Fin 4) :
    ∃ g, (∀ k j, SelectionR R g (f k) (f j) ↔
      j = semanticAssignment .zero (characteristic {k | R (f k) (w Y)}) (fun _ _ => 0) (Sum.inr i) k) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![w 0,g] := by
  apply exists_graph_of_numeric_formula R hR hmodel
    (intrinsicBuiltinTemplate 0 z a m Y i) w h
  intro k j
  rw [intrinsicBuiltinTemplate_model R hR 0 z a m Y w h hExt hLiteral .zero (fun _ _ => 0)]
  constructor
  · rintro ⟨t,ht,he⟩
    have h0 := h.2.2.2.1 (ht 0)
    have h1 := h.2.2.2.1 (ht 1)
    simpa only [← h0,← h1] using he
  · intro he
    exact ⟨![k,j],by intro j; fin_cases j <;> rfl,he⟩

set_option linter.concreteInstances false in
/-- Composition graph, constructed by literal replacement from the original
internal child graphs. -/
theorem exists_composition_graph (hmodel : ℕ ⊨ membershipTheory)
    {ω z : ℕ} {f B C : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (b c : ℕ)
    (hb : ∀ i j, SelectionR R b (f i) (f j) ↔ j = B i)
    (hc : ∀ i j, SelectionR R c (f i) (f j) ↔ j = C i) :
    ∃ g, (∀ i j, SelectionR R g (f i) (f j) ↔ j = B (C i)) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![ω,g] := by
  let φ : membershipLanguage.Formula (Fin 3 ⊕ Fin 2) :=
    ((memFormula (Sum.inr ()) (Sum.inl (Sum.inl 0)) ⊓
      selectionFormula (Sum.inl (Sum.inl 2)) (Sum.inl (Sum.inr 0)) (Sum.inr ())) ⊓
      selectionFormula (Sum.inl (Sum.inl 1)) (Sum.inr ()) (Sum.inl (Sum.inr 1))).iExs Unit
  apply exists_graph_of_numeric_formula R hR hmodel φ ![ω,b,c] h (fun i => B (C i))
  intro i j
  simp only [φ,Formula.realize_iExs,Formula.realize_inf,
    Models.memFormula_semantics hR,selectionFormula_semantics hR]
  change (∃ t : Unit → ℕ, (R (t ()) ω ∧ SelectionR R c (f i) (t ())) ∧
    SelectionR R b (t ()) (f j)) ↔ j = B (C i)
  constructor
  · rintro ⟨t,⟨ht,hc0⟩,hb0⟩
    obtain ⟨k,hk⟩ := (h.2.2.2.2.2 (t ())).mp ht
    have hk' := (hc i k).mp (hk ▸ hc0)
    have hj := (hb k j).mp (hk ▸ hb0)
    exact hj.trans (congrArg B hk')
  · intro hj
    refine ⟨fun _ => f (C i),⟨(h.2.2.2.2.2 _).mpr ⟨C i,rfl⟩,(hc i _).mpr rfl⟩,?_⟩
    exact (hb _ _).mpr hj

set_option linter.concreteInstances false in
/-- Pairing of the outputs of two existing child graphs is an actual new
internal graph. Its numeric pairing data come from the literal axioms. -/
theorem exists_pair_graph (hmodel : ℕ ⊨ membershipTheory)
    (ω z a m b c : ℕ) {f B C : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    (hb : ∀ i j, SelectionR R b (f i) (f j) ↔ j = B i)
    (hc : ∀ i j, SelectionR R c (f i) (f j) ↔ j = C i) :
    ∃ g, (∀ i j, SelectionR R g (f i) (f j) ↔ j = Nat.pair (B i) (C i)) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![ω,g] := by
  let w : Fin 6 → ℕ := ![ω,z,a,m,b,c]
  let r : Fin 4 → Fin 6 := ![0,1,2,3]
  have hwr : w ∘ r = ![ω,z,a,m] := by funext i; fin_cases i <;> rfl
  have hLit : (arithmeticGraphAxiomsFormula (0 : Fin 6) 1 2 3).Realize w := by
    apply (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 r w).mp
    rw [hwr]
    exact hLiteral
  let pairTemplate : membershipLanguage.Formula (Fin 6 ⊕ Fin 3) := numericPairingFormula (Sum.inl (0 : Fin 6)) (Sum.inl 1)
    (Sum.inl 2) (Sum.inl 3) (Sum.inr 0) (Sum.inr 1) (Sum.inr 2)
  let bindPair : (Fin 6 ⊕ Fin 3) → ((Fin 6 ⊕ Fin 2) ⊕ Fin 2) :=
    Sum.elim (fun k => Sum.inl (Sum.inl k))
      (fun k => if k = 0 then Sum.inr 0 else if k = 1 then Sum.inr 1 else Sum.inl (Sum.inr 1))
  let φ : membershipLanguage.Formula (Fin 6 ⊕ Fin 2) :=
    ((selectionFormula (Sum.inl (Sum.inl 4)) (Sum.inl (Sum.inr 0)) (Sum.inr 0) ⊓
      selectionFormula (Sum.inl (Sum.inl 5)) (Sum.inl (Sum.inr 0)) (Sum.inr 1)) ⊓
      pairTemplate.relabel bindPair).iExs (Fin 2)
  apply exists_graph_of_numeric_formula R hR hmodel φ w h (fun i => Nat.pair (B i) (C i))
  intro i j
  have hVal (q : Fin 2 → ℕ) : Sum.elim (Sum.elim w ![f i,f j]) q ∘ bindPair =
      Sum.elim w ![q 0,q 1,f j] := by
    funext k
    cases k with
    | inl => rfl
    | inr k => fin_cases k <;> rfl
  simp only [φ,Formula.realize_iExs,Formula.realize_inf,selectionFormula_semantics hR,
    Formula.realize_relabel,hVal]
  change (∃ q : Fin 2 → ℕ, (SelectionR R b (f i) (q 0) ∧ SelectionR R c (f i) (q 1)) ∧
    pairTemplate.Realize (Sum.elim w ![q 0,q 1,f j])) ↔ _
  constructor
  · rintro ⟨q,⟨hqb,hqc⟩,hp⟩
    obtain ⟨t,ht,hp⟩ := (numericPairingFormula_model R hR (0 : Fin 6) 1 2 3 w h hExt hLit _).mp hp
    have h0 := (hb i (t 0)).mp ((ht 0) ▸ hqb)
    have h1 := (hc i (t 1)).mp ((ht 1) ▸ hqc)
    have h2 := h.2.2.2.1 (ht 2)
    simpa only [← h2,h0,h1] using hp
  · intro hj
    refine ⟨![f (B i),f (C i)],⟨(hb i _).mpr rfl,(hc i _).mpr rfl⟩,?_⟩
    apply (numericPairingFormula_model R hR (0 : Fin 6) 1 2 3 w h hExt hLit _).mpr
    exact ⟨![B i,C i,j],by intro k; fin_cases k <;> rfl,hj⟩

end
end TuringJump.Coding.MembershipSyntax
