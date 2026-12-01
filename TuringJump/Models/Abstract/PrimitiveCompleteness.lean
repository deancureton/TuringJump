module

public import TuringJump.Models.Abstract.IntrinsicEvaluation
public import TuringJump.Models.Abstract.PrimitiveRecursion
public import TuringJump.Coding.Abstract.PrimitiveGraphConstructors

/-! # Actual primitive oracle graph completeness in arbitrary standard membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language Coding Coding.PrimitiveCode Coding.MembershipSyntax
open Coding.AbstractDefinableGraphs

private theorem canonical_slot_code (c : PrimitiveCode) (g : ℕ → ℕ) (i : Slots c) :
    ∃ d, canonicalAssignment c g i = eval g d := by
  induction c with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle => exact ⟨.oracle,rfl⟩
  | pair c d hc hd =>
    rcases i with i | (i | i)
    · exact ⟨.pair c d,rfl⟩
    · exact hc i
    · exact hd i
  | comp c d hc hd =>
    rcases i with i | (i | i)
    · exact ⟨.comp c d,rfl⟩
    · exact hc i
    · exact hd i
  | prec c d hc hd =>
    rcases i with i | (i | i)
    · exact ⟨.prec c d,rfl⟩
    · exact hc i
    · exact hd i

private theorem lift_valuation {α β q : Type} (w : α → ℕ)
    (a : β → ℕ) (v : q → ℕ) :
    Sum.elim (Sum.elim w a) v ∘ Sum.map Sum.inl id = Sum.elim w v := by
  funext i
  cases i <;> rfl

section
-- Membership interpretations on this fixed carrier are intentionally arbitrary.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

/-- Structural construction of the graph of every original primitive oracle
program. Primitive recursion uses the actual finite-history construction. -/
theorem exists_primitive_graph (hmodel : ℕ ⊨ membershipTheory)
    (ω z a m Y : ℕ) {f : ℕ → ℕ} (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,a,m])
    (c : PrimitiveCode) :
    ∃ g, (∀ i j, SelectionR R g (f i) (f j) ↔
      j = eval (characteristic {n | R (f n) Y}) c i) ∧
      (functionGraphFormula (0 : Fin 2) 1).Realize ![ω,g] := by
  let w : Fin 5 → ℕ := ![ω,z,a,m,Y]
  let r : Fin 4 → Fin 5 := ![0,1,2,3]
  have hwr : w ∘ r = ![ω,z,a,m] := by funext i; fin_cases i <;> rfl
  have hLit : (arithmeticGraphAxiomsFormula (0 : Fin 5) 1 2 3).Realize w := by
    apply (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 r w).mp
    rw [hwr]
    exact hLiteral
  have hBuilt (i : Fin 4) := exists_builtin_graph R hR hmodel (1 : Fin 5) 2 3 4 w h hExt hLit i
  induction c with
  | zero => exact exists_zero_graph R hR hmodel h
  | succ => simpa [semanticAssignment,eval,w] using hBuilt 0
  | left => simpa [semanticAssignment,eval,w] using hBuilt 1
  | right => simpa [semanticAssignment,eval,w] using hBuilt 2
  | oracle => simpa [semanticAssignment,eval,w] using hBuilt 3
  | pair c d hc hd =>
    obtain ⟨b,hb,_⟩ := hc
    obtain ⟨q,hq,_⟩ := hd
    exact exists_pair_graph R hR hmodel ω z a m b q h hExt hLiteral hb hq
  | comp c d hc hd =>
    obtain ⟨b,hb,_⟩ := hc
    obtain ⟨q,hq,_⟩ := hd
    simpa only [eval] using exists_composition_graph R hR hmodel
      (B := eval (characteristic {n | R (f n) Y}) c)
      (C := eval (characteristic {n | R (f n) Y}) d) h b q hb hq
  | prec c d hc hd =>
    obtain ⟨b,hb,_⟩ := hc
    obtain ⟨q,hq,_⟩ := hd
    obtain ⟨g,hvalid,hselect,_⟩ := exists_primitiveRecursionGraph R hR hmodel h hExt hLiteral
      (eval (characteristic {n | R (f n) Y}) c) (eval (characteristic {n | R (f n) Y}) d) hb hq
    exact ⟨g,by simpa only [primitiveRecursionValue_eq_eval] using hselect,hvalid⟩

/-- Completeness is proved by constructing every finite graph slot in the
original model, including all recursion nodes. No graph-closure field occurs. -/
theorem intrinsicEvaluationWithArithmetic_iff (hmodel : ℕ ⊨ membershipTheory)
    {α : Type} (c : PrimitiveCode) (ω z a m Y x y : α) (w : α → ℕ) {f : ℕ → ℕ}
    (h : StandardOmegaWitness R (w ω) (w z) f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y)
    (hLiteral : (arithmeticGraphAxiomsFormula ω z a m).Realize w) :
    (intrinsicEvaluationWithArithmeticFormula c ω z a m Y x y).Realize w ↔
      ∃ i j, w x = f i ∧ w y = f j ∧
        j = eval (characteristic {n | R (f n) (w Y)}) c i := by
  constructor
  · exact intrinsicEvaluationWithArithmetic_sound R hR c ω z a m Y x y w h hExt hLiteral
  · rintro ⟨i,j,hx,hy,hj⟩
    let g := characteristic {n | R (f n) (w Y)}
    let A := canonicalAssignment c g
    let r : Fin 4 → α := ![ω,z,a,m]
    have hwr : w ∘ r = ![w ω,w z,w a,w m] := by funext k; fin_cases k <;> rfl
    have hRaw : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![w ω,w z,w a,w m] := by
      have ht := (arithmeticGraphAxioms_context R hR (0 : Fin 4) 1 2 3 r w).mpr hLiteral
      rwa [hwr] at ht
    have hGraphs (s : Slots c) : ∃ q,
        (∀ n k, SelectionR R q (f n) (f k) ↔ k = A s n) ∧
        (functionGraphFormula (0 : Fin 2) 1).Realize ![w ω,q] := by
      obtain ⟨d,hd⟩ := canonical_slot_code c g s
      obtain ⟨q,hq,hv⟩ := exists_primitive_graph R hR hmodel (w ω) (w z) (w a) (w m) (w Y)
        h hExt hRaw d
      exact ⟨q,by simpa only [A,hd] using hq,hv⟩
    choose q hF hV using hGraphs
    let Γ := α ⊕ Slots c
    let builtin := intrinsicBuiltinTemplate ω z a m Y
    let unary : UnarySymbols c → membershipLanguage.Formula (Γ ⊕ Fin 2) :=
      Sum.elim (fun s => graphTemplate (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr s))
        (Sum.inr 0) (Sum.inr 1))
        (fun s => (builtin s).relabel (Sum.map Sum.inl id))
    let dom : membershipLanguage.Formula (Γ ⊕ Unit) :=
      memFormula (Sum.inr ()) (Sum.inl (Sum.inl ω))
    let pair0 := numericPairingFormula (Sum.inl ω) (Sum.inl z) (Sum.inl a) (Sum.inl m)
      (Sum.inr (0 : Fin 3)) (Sum.inr 1) (Sum.inr 2)
    let pair : membershipLanguage.Formula (Γ ⊕ Fin 3) := pair0.relabel (Sum.map Sum.inl id)
    have hdom (t) : R t (w ω) ↔ ∃ n, t = f n :=
      (h.2.2.2.2.2 t).trans (exists_congr (fun n => eq_comm))
    have hd (t : ℕ) : dom.Realize (Sum.elim (Sum.elim w q) (fun _ => t)) ↔ ∃ n, t = f n := by
      rw [Models.memFormula_semantics hR]
      exact hdom t
    have hup (s : UnarySymbols c) (b : Fin 2 → ℕ) :
        (unary s).Realize (Sum.elim (Sum.elim w q) b) ↔
          ∃ t : Fin 2 → ℕ, (∀ k, b k = f (t k)) ∧ t 1 = semanticAssignment c g A s (t 0) := by
      cases s with
      | inl s =>
        exact Coding.AbstractNaturalFunctions.graphTemplate_vector hR
          (Sum.inl (Sum.inl ω)) (Sum.inl (Sum.inr s)) (Sum.elim w q) f b hdom (A s) (hF s)
      | inr s =>
        simp only [unary,Sum.elim_inr,Formula.realize_relabel]
        rw [lift_valuation w q b]
        exact intrinsicBuiltinTemplate_model R hR ω z a m Y w h hExt hLiteral c A s b
    have hp (b : Fin 3 → ℕ) : pair.Realize (Sum.elim (Sum.elim w q) b) ↔
        ∃ t : Fin 3 → ℕ, (∀ k, b k = f (t k)) ∧ t 2 = Nat.pair (t 0) (t 1) := by
      simp only [pair,Formula.realize_relabel]
      rw [lift_valuation w q b]
      exact numericPairingFormula_model R hR ω z a m w h hExt hLiteral b
    simp only [intrinsicEvaluationWithArithmeticFormula,primitiveEvaluationFormula,
      Formula.realize_iExs,Formula.realize_inf,Formula.realize_iInf]
    refine ⟨q,⟨?_,?_⟩,?_⟩
    · intro s
      apply (functionGraphFormula_semantics hR (Sum.inl ω) (Sum.inr s) (Sum.elim w q)).mpr
      exact (functionGraphFormula_semantics hR (0 : Fin 2) 1 ![w ω,q s]).mp (hV s)
    · exact (OrderLanguage.realize_primitiveEquationsFormula_on c (Sum.inl z) dom unary pair
        (Sum.elim w q) f h.2.2.2.1 h.2.2.1.symm hd g A hup hp).mpr
        (canonicalAssignment_equations c g)
    · apply (Coding.AbstractNaturalFunctions.graphTemplate_semantics hR _ _ _ _ _).mpr
      change R (w x) (w ω) ∧ R (w y) (w ω) ∧ SelectionR R (q (outputSlot c)) (w x) (w y)
      rw [hx,hy]
      refine ⟨(hdom _).mpr ⟨i,rfl⟩,(hdom _).mpr ⟨j,rfl⟩,(hF _ _ _).mpr ?_⟩
      exact hj.trans (congrFun
        ((outputSlot_apply c A).trans (output_canonicalAssignment c g)) i).symm

end
end TuringJump.Models
