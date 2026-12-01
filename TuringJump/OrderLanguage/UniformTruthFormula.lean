module

public import TuringJump.Models.Satisfaction.Programs
public import TuringJump.OrderLanguage.ArithmeticEvaluationFormula
public import TuringJump.Coding.Relations.TraceRealization

/-! # Actual uniform encoded truth in the pure degree-order language -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding
open Coding.PrimitiveCode Coding.MembershipSyntax

noncomputable def truthComputationTemplate {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (i : Fin 4) :
    Language.order.Formula (α ⊕ Fin 2) :=
  arithmeticEvaluationFormula (Models.truthProgram i)
    (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
    (Sum.inl z) (Sum.inl ∘ d) (Sum.inr 0) (Sum.inr 1)

noncomputable def truthUnaryCodeTemplate {α : Type} (V : RelationParams 1 → α) (_ : Unit) :
    Language.order.Formula (α ⊕ Unit) :=
  decodedUnaryFormula (Sum.inl ∘ V) (Sum.inr ())


noncomputable def predicateBinaryCodeTemplate {α ρ : Type}
    (B : ρ → RelationParams 2 → α) (i : ρ) : Language.order.Formula (α ⊕ Fin 2) :=
  decodedBinaryFormula (Sum.inl ∘ B i) (Sum.inr 0) (Sum.inr 1)

/-- One finite pure-order formula for all encoded first-order formulas and finite valuation codes.
Every computation node is bound by the graph compiler. -/
noncomputable def numericRelationFormula {α ρ : Type} (φ : NumericFormula (Fin 4) Unit ρ 0)
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (B : ρ → RelationParams 2 → α) (V : RelationParams 1 → α) : Language.order.Formula α :=
  (NumericFormula.compile z (computationDomainTemplate d)
    (truthComputationTemplate d s a m z) (computationPairingTemplate d s a m)
    (truthUnaryCodeTemplate V) (predicateBinaryCodeTemplate B) φ).relabel
      (Sum.elim id Fin.elim0)

theorem realize_numericRelationFormula {α ρ : Type} (φ : NumericFormula (Fin 4) Unit ρ 0)
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (B : ρ → RelationParams 2 → α) (V : RelationParams 1 → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j) :
    (numericRelationFormula φ d s a m z B V).Realize w ↔
      NumericFormula.Realize truthOperations (fun _ n => n ∈ computationTrace (w ∘ V) E)
        (fun i n l => decodedBinary (w ∘ B i) (E n).1 (E l).1) φ Fin.elim0 := by
  have hE : Function.Injective (fun n => (E n).1) :=
    fun _ _ h => E.injective (Subtype.ext h)
  have hd (x : ClassicalDegree) :
      (computationDomainTemplate d).Realize (Sum.elim w (fun _ => x)) ↔
        ∃ n, x = (E n).1 := by
    rw [realize_computationDomainTemplate]
    constructor
    · intro hx
      exact ⟨E.symm ⟨x,hx⟩,(congrArg Subtype.val (E.apply_symm_apply ⟨x,hx⟩)).symm⟩
    · rintro ⟨n,rfl⟩
      exact (E n).2
  have ho (i : Fin 4) (b : Fin 2 → ClassicalDegree) :
      (truthComputationTemplate d s a m z i).Realize (Sum.elim w b) ↔
        ∃ t : Fin 2 → ℕ, (∀ j, b j = (E (t j)).1) ∧
          t 1 = truthOperations i (t 0) := by
    rw [truthComputationTemplate,realize_arithmeticEvaluationFormula
      (Models.truthProgram i) (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
      (Sum.inl z) (Sum.inl ∘ d) (Sum.inr 0) (Sum.inr 1) (Sum.elim w b) E hz hs ha hm]
    simp only [Models.eval_truthProgram]
    constructor
    · rintro ⟨x,y,hx,hy,he⟩
      exact ⟨![x,y],by intro j; fin_cases j <;> assumption,he⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t 0,t 1,ht 0,ht 1,he⟩
  have hu (i : Unit) (n : ℕ) :
      (truthUnaryCodeTemplate V i).Realize (Sum.elim w (fun _ => (E n).1)) ↔
        n ∈ computationTrace (w ∘ V) E := by
    rw [truthUnaryCodeTemplate,realize_unaryCodeFormula]
    rfl
  have hb (i : ρ) (x y : ℕ) :
      (predicateBinaryCodeTemplate B i).Realize (Sum.elim w ![(E x).1,(E y).1]) ↔
        decodedBinary (w ∘ B i) (E x).1 (E y).1 := by
    rw [predicateBinaryCodeTemplate,realize_binaryCodeFormula]
    rfl
  have hp (b : Fin 3 → ClassicalDegree) :
      (computationPairingTemplate d s a m).Realize (Sum.elim w b) ↔
        ∃ t : Fin 3 → ℕ, (∀ j, b j = (E (t j)).1) ∧ t 2 = Nat.pair (t 0) (t 1) := by
    rw [realize_computationPairingTemplate]
    exact pairingGraph_global_iff _ _ _ _ E (pairingGraph_iff _ _ _ _ E hs ha hm) b
  rw [numericRelationFormula,Formula.realize_relabel]
  have he : w ∘ Sum.elim id (Fin.elim0 : Fin 0 → α) =
      Sum.elim w ((fun n => (E n).1) ∘ (Fin.elim0 : Fin 0 → ℕ)) := by
    funext i
    cases i with
    | inl => rfl
    | inr i => exact Fin.elim0 i
  rw [he,NumericFormula.realize_compile z _ _ _ _ _ w (fun n => (E n).1)
    hE hz.symm truthOperations (fun _ n => n ∈ computationTrace (w ∘ V) E)
    (fun i n l => decodedBinary (w ∘ B i) (E n).1 (E l).1) hd ho hp hu hb]


end TuringJump.OrderLanguage
