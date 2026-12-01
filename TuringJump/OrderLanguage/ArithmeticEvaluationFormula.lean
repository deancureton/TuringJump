module

public import TuringJump.OrderLanguage.PrimitiveEvaluationFormula
public import TuringJump.OrderLanguage.ComputationOperationsFormula

/-! # Actual arithmetic/oracle instantiation of the primitive evaluation compiler -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode

noncomputable def arithmeticEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α) (x y : α) :
    Language.order.Formula α :=
  primitiveEvaluationFormula c z d (computationBuiltinTemplate d s a m z U)
    (computationPairingTemplate d s a m) x y

theorem realize_arithmeticEvaluationFormula {α : Type}
    (c : Coding.PrimitiveCode) (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (U : RelationParams 1 → α) (x y : α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j) :
    (arithmeticEvaluationFormula c d s a m z U x y).Realize w ↔
      ∃ i j, w x = (E i).1 ∧ w y = (E j).1 ∧
        j = PrimitiveCode.eval (characteristic (computationTrace (w ∘ U) E)) c i := by
  have hp := pairingGraph_iff (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m) E hs ha hm
  apply realize_primitiveEvaluationFormula c z d _ _ x y w E hz.symm
    (characteristic (computationTrace (w ∘ U) E))
  · intro i v
    rw [realize_computationBuiltinTemplate]
    rw [← computationBuiltin_eq_semanticAssignment]
    apply guarded_graph_iff E _ _
    · intro x y hg
      fin_cases i <;> simp [ComputationBuiltinGraph,normalizedBinary] at hg <;>
        exact ⟨hg.1,hg.2.1⟩
    · exact computationBuiltinGraph_iff _ _ _ _ _ _ E hz hs hp i
  · intro v
    rw [realize_computationPairingTemplate]
    exact pairingGraph_global_iff _ _ _ _ E hp v


end TuringJump.OrderLanguage
