module

public import TuringJump.OrderLanguage.ArithmeticEvaluationFormula
public import TuringJump.Coding.Primitive.Reduction

/-! # Actual reducibility of coded predicate traces in the pure order language -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language
open Coding Coding.PrimitiveCode

namespace ReductionTrace

noncomputable def numberEx {α : Type} (d : RelationParams 1 → α)
    (p : Language.order.Formula (α ⊕ Unit)) : Language.order.Formula α :=
  (computationDomainTemplate d ⊓ p).iExs Unit

noncomputable def numberAll {α : Type} (d : RelationParams 1 → α)
    (p : Language.order.Formula (α ⊕ Unit)) : Language.order.Formula α :=
  ((computationDomainTemplate d).imp p).iAlls Unit

private theorem realize_numberEx {α : Type} (d : RelationParams 1 → α)
    (p : Language.order.Formula (α ⊕ Unit)) (w : α → ClassicalDegree)
    (E : ℕ ≃ DecodedDomain (w ∘ d)) :
    (numberEx d p).Realize w ↔
      ∃ n, p.Realize (Sum.elim w (fun _ => (E n).1)) := by
  simp only [numberEx,Formula.realize_iExs,Formula.realize_inf]
  constructor
  · rintro ⟨v,hv,hp⟩
    have hd := (realize_computationDomainTemplate d w (v ())).mp hv
    let n := E.symm ⟨v (),hd⟩
    have hn : (E n).1 = v () := congrArg Subtype.val (E.apply_symm_apply _)
    refine ⟨n,?_⟩
    have he : (fun _ : Unit => (E n).1) = v := by funext i; rw [hn]
    simpa only [he] using hp
  · rintro ⟨n,hp⟩
    exact ⟨fun _ => (E n).1,(realize_computationDomainTemplate d w _).mpr (E n).2,hp⟩

private theorem realize_numberAll {α : Type} (d : RelationParams 1 → α)
    (p : Language.order.Formula (α ⊕ Unit)) (w : α → ClassicalDegree)
    (E : ℕ ≃ DecodedDomain (w ∘ d)) :
    (numberAll d p).Realize w ↔
      ∀ n, p.Realize (Sum.elim w (fun _ => (E n).1)) := by
  simp only [numberAll,Formula.realize_iAlls,Formula.realize_imp]
  constructor
  · intro h n
    exact h (fun _ => (E n).1)
      ((realize_computationDomainTemplate d w _).mpr (E n).2)
  · intro h v hv
    have hd := (realize_computationDomainTemplate d w (v ())).mp hv
    let n := E.symm ⟨v (),hd⟩
    have hn : (E n).1 = v () := congrArg Subtype.val (E.apply_symm_apply _)
    have he : (fun _ : Unit => (E n).1) = v := by funext i; rw [hn]
    simpa only [he] using h n

/-- Three actual unary graphs: the target characteristic bit, the fixed
convergence verifier with the source oracle, and successor. -/
noncomputable def reductionOperations {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (i : Fin 3) : Language.order.Formula (α ⊕ Fin 2) :=
  if i = 0 then computationBuiltinTemplate d s a m z X 3
  else if i = 1 then arithmeticEvaluationFormula convergenceCheckCode
    (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
    (Sum.inl z) (Sum.inl ∘ Y) (Sum.inr 0) (Sum.inr 1)
  else computationBuiltinTemplate d s a m z X 0

def reductionCheckTerm : ComputationTerm (Fin 3) (Fin 3) :=
  .unary 1 (.pair (.pair (.pair (.var 0) (.var 1)) (.var 2)) (.unary 0 (.var 1)))

/-- All tuple nodes and the target bit are bound by the finite graph compiler;
the common result is forced to be the successor of zero. -/
noncomputable def reductionCheckFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (e n fuel : α) : Language.order.Formula α :=
  let ops := reductionOperations d s a m z X Y
  let pair := computationPairingTemplate d s a m
  let bind : α ⊕ (Fin 3 ⊕ Unit) → α ⊕ Unit :=
    Sum.elim Sum.inl (Sum.elim (fun i => Sum.inl (![e,n,fuel] i)) Sum.inr)
  (((ComputationTerm.graph z ops pair reductionCheckTerm).relabel bind) ⊓
    ((ComputationTerm.graph z ops pair (.unary 2 .zero : ComputationTerm (Fin 3) (Fin 3))).relabel bind)).iExs Unit

private theorem realize_reductionCheckFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (e n fuel : α) (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j)
    (i j k : ℕ) (he : w e = (E i).1) (hn : w n = (E j).1)
    (hfuel : w fuel = (E k).1) :
    (reductionCheckFormula d s a m z X Y e n fuel).Realize w ↔
      PrimitiveCode.eval (characteristic (computationTrace (w ∘ Y) E)) convergenceCheckCode
        (Nat.pair (Nat.pair (Nat.pair i j) k)
          (characteristic (computationTrace (w ∘ X) E) j)) = 1 := by
  let F : Fin 3 → ℕ → ℕ := fun t => if t = 0 then
    characteristic (computationTrace (w ∘ X) E) else if t = 1 then
    PrimitiveCode.eval (characteristic (computationTrace (w ∘ Y) E)) convergenceCheckCode
    else Nat.succ
  have hi : Function.Injective (fun n => (E n).1) :=
    fun _ _ h => E.injective (Subtype.ext h)
  have hp := pairingGraph_iff (w ∘ d) (w ∘ s) (w ∘ a) (w ∘ m) E hs ha hm
  have hops : ∀ t v, (reductionOperations d s a m z X Y t).Realize (Sum.elim w v) ↔
      ∃ b : Fin 2 → ℕ, (∀ l, v l = (E (b l)).1) ∧ b 1 = F t (b 0) := by
    intro t v
    fin_cases t
    · change (computationBuiltinTemplate d s a m z X 3).Realize (Sum.elim w v) ↔ _
      rw [realize_computationBuiltinTemplate]
      exact guarded_graph_iff E _ _
        (by intro x y h; exact ⟨h.1,h.2.1⟩)
        (computationBuiltinGraph_iff _ _ _ _ _ _ E hz hs hp 3) v
    · change (arithmeticEvaluationFormula convergenceCheckCode
        (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
        (Sum.inl z) (Sum.inl ∘ Y) (Sum.inr 0) (Sum.inr 1)).Realize (Sum.elim w v) ↔ _
      rw [realize_arithmeticEvaluationFormula convergenceCheckCode
        (Sum.inl ∘ d) (Sum.inl ∘ s) (Sum.inl ∘ a) (Sum.inl ∘ m)
        (Sum.inl z) (Sum.inl ∘ Y) (Sum.inr 0) (Sum.inr 1)
        (Sum.elim w v) E hz hs ha hm]
      constructor
      · rintro ⟨u,t,hu,ht,h⟩
        refine ⟨![u,t],?_,h⟩
        intro l; fin_cases l <;> assumption
      · rintro ⟨b,hb,h⟩; exact ⟨b 0,b 1,hb 0,hb 1,h⟩
    · change (computationBuiltinTemplate d s a m z X 0).Realize (Sum.elim w v) ↔ _
      rw [realize_computationBuiltinTemplate]
      exact guarded_graph_iff E _ _
        (by intro x y h; exact ⟨h.1,h.2.1⟩)
        (computationBuiltinGraph_iff _ _ _ _ _ _ E hz hs hp 0) v
  have hpair : ∀ v, (computationPairingTemplate d s a m).Realize (Sum.elim w v) ↔
      ∃ b : Fin 3 → ℕ, (∀ l, v l = (E (b l)).1) ∧ b 2 = Nat.pair (b 0) (b 1) := by
    intro v
    rw [realize_computationPairingTemplate]
    exact pairingGraph_global_iff _ _ _ _ E hp v
  have hb (v : Unit → ClassicalDegree) :
      Sum.elim w v ∘ Sum.elim Sum.inl
        (Sum.elim (fun t : Fin 3 => Sum.inl (![e,n,fuel] t)) Sum.inr) =
      Sum.elim w (Sum.elim ((fun n => (E n).1) ∘ ![i,j,k]) (fun _ => v ())) := by
    funext t
    rcases t with t | (t | t)
    · rfl
    · fin_cases t <;> assumption
    · cases t; rfl
  simp only [reductionCheckFormula,Formula.realize_iExs,Formula.realize_inf,
    Formula.realize_relabel,hb]
  have hg (t : ComputationTerm (Fin 3) (Fin 3)) (y : ClassicalDegree) :=
    ComputationTerm.realize_graph_on z _ _ w (fun n => (E n).1) hi hz.symm F Nat.pair
      hops hpair t ![i,j,k] y
  simp only [hg]
  change (∃ v : Unit → ClassicalDegree,
    v () = (E (PrimitiveCode.eval (characteristic (computationTrace (w ∘ Y) E))
      convergenceCheckCode (Nat.pair (Nat.pair (Nat.pair i j) k)
        (characteristic (computationTrace (w ∘ X) E) j)))).1 ∧ v () = (E 1).1) ↔ _
  constructor
  · rintro ⟨v,hv,hv'⟩; exact hi (hv.symm.trans hv')
  · intro h; exact ⟨fun _ => (E 1).1,by rw [h],rfl⟩

noncomputable def reductionFuelFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (e n : α) : Language.order.Formula α :=
  numberEx d (reductionCheckFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
    (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) (Sum.inl ∘ X) (Sum.inl ∘ Y)
    (Sum.inl e) (Sum.inl n) (Sum.inr ()))

noncomputable def reductionInputFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (e : α) : Language.order.Formula α :=
  numberAll d (reductionFuelFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
    (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) (Sum.inl ∘ X) (Sum.inl ∘ Y)
    (Sum.inl e) (Sum.inr ()))

end ReductionTrace
open ReductionTrace

/-- A fixed finite pure-order formula; the program index is quantified, not a
free parameter. The target bit checks membership and nonmembership alike. -/
noncomputable def reductionTraceFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α) :
    Language.order.Formula α :=
  numberEx d (reductionInputFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
    (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) (Sum.inl ∘ X) (Sum.inl ∘ Y)
    (Sum.inr ()))

/-- Exact reducibility for any chosen standard presentation. The same `E` is used for both traces
and all computations. -/
theorem realize_reductionTraceFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α) (X Y : RelationParams 1 → α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j) :
    (reductionTraceFormula d s a m z X Y).Realize w ↔
      SetReducible (computationTrace (w ∘ X) E) (computationTrace (w ∘ Y) E) := by
  rw [setReducible_iff_primitive, reductionTraceFormula, realize_numberEx d _ w E]
  apply exists_congr
  intro e
  rw [reductionInputFormula,realize_numberAll (Sum.inl ∘ d) _
    (Sum.elim w (fun _ => (E e).1)) E]
  apply forall_congr'
  intro n
  erw [reductionFuelFormula,realize_numberEx (Sum.inl ∘ Sum.inl ∘ d) _
    (Sum.elim (Sum.elim w (fun _ => (E e).1)) (fun _ => (E n).1)) E]
  apply exists_congr
  intro fuel
  exact realize_reductionCheckFormula
    (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ d) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ s)
    (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ a) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ m)
    (Sum.inl (Sum.inl (Sum.inl z)))
    (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ X) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Y)
    (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr ())) (Sum.inr ())
    (Sum.elim (Sum.elim (Sum.elim w (fun _ => (E e).1))
      (fun _ => (E n).1)) (fun _ => (E fuel).1)) E hz hs ha hm e n fuel rfl rfl rfl


end TuringJump.OrderLanguage
