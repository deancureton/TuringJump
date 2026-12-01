module

public import TuringJump.OrderLanguage.ReductionTraceFormula
public import TuringJump.Coding.Relations.TraceRealization
public import TuringJump.Models.Abstract.ArithmeticClosure

/-! # Finite pure-order comparison of native traces across represented models

Both models use the same external coding domain, but retain their own membership
relations and standard-natural enumerations. No ambient degree assignment is assumed.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding Models

private theorem realize_unary {α : Type} (p : RelationParams 1 → α) (x : α)
    (w : α → ClassicalDegree) :
    (decodedUnaryFormula p x).Realize w ↔ Coding.decodedUnary (w ∘ p) (w x) := by
  simp only [decodedUnaryFormula,Formula.realize_relabel,Coding.decodedUnary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun _ : Fin 1 => x) p =
      Sum.elim (fun _ => w x) (w ∘ p) := by
    funext i; cases i <;> rfl
  rw [h]

private theorem realize_binary {α : Type} (p : RelationParams 2 → α) (x y : α)
    (w : α → ClassicalDegree) :
    (decodedBinaryFormula p x y).Realize w ↔ Coding.decodedBinary (w ∘ p) (w x) (w y) := by
  simp only [decodedBinaryFormula,Formula.realize_relabel,Coding.decodedBinary,
    Coding.decodedRelation]
  have h : w ∘ Sum.elim (fun i : Fin 2 => if i = 0 then x else y) p =
      Sum.elim (fun i => if i = 0 then w x else w y) (w ∘ p) := by
    funext i
    cases i with
    | inl i => simp only [Function.comp_apply,Sum.elim_inl]; split <;> rfl
    | inr i => rfl
  rw [h]

/-- On each domain name n, P holds exactly when some domain name u is both
F-related to n and R-related to X. Every auxiliary object is bound. -/
noncomputable def modelTracePredicateFormula {α : Type}
    (d : RelationParams 1 → α) (R F : RelationParams 2 → α)
    (X : α) (P : RelationParams 1 → α) : Language.order.Formula α :=
  ((decodedUnaryFormula (Sum.inl ∘ d) (Sum.inr ())).imp
    ((decodedUnaryFormula (Sum.inl ∘ P) (Sum.inr ())).iff
      (((decodedUnaryFormula (Sum.inl ∘ Sum.inl ∘ d) (Sum.inr ())) ⊓
        (decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ F)
          (Sum.inl (Sum.inr ())) (Sum.inr ()) ⊓
         decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ R)
          (Sum.inr ()) (Sum.inl (Sum.inl X)))).iExs Unit))).iAlls Unit

private theorem realize_modelTracePredicate_raw {α : Type}
    (d : RelationParams 1 → α) (R F : RelationParams 2 → α)
    (X : α) (P : RelationParams 1 → α) (w : α → ClassicalDegree) :
    (modelTracePredicateFormula d R F X P).Realize w ↔
      ∀ n, decodedUnary (w ∘ d) n →
        (decodedUnary (w ∘ P) n ↔ ∃ u, decodedUnary (w ∘ d) u ∧
          decodedBinary (w ∘ F) n u ∧ decodedBinary (w ∘ R) u (w X)) := by
  simp only [modelTracePredicateFormula,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iff,Formula.realize_iExs,Formula.realize_inf,realize_unary,
    realize_binary]
  constructor
  · intro h n hn
    constructor
    · intro hp
      obtain ⟨u,hu,hf,hr⟩ := (h (fun _ => n) hn).mp hp
      exact ⟨u (),hu,hf,hr⟩
    · rintro ⟨u,hu,hf,hr⟩
      exact (h (fun _ => n) hn).mpr ⟨fun _ => u,hu,hf,hr⟩
  · intro h n hn
    constructor
    · intro hp
      obtain ⟨u,hu,hf,hr⟩ := (h (n ()) hn).mp hp
      exact ⟨fun _ => u,hu,hf,hr⟩
    · rintro ⟨u,hu,hf,hr⟩
      exact (h (n ()) hn).mpr ⟨u (),hu,hf,hr⟩

/-- Exact native trace for the original relation and enumeration. The graph hypothesis specifies
its recognition property, rather than supplying a predicate code. -/
theorem realize_modelTracePredicateFormula {α : Type}
    (d : RelationParams 1 → α) (R F : RelationParams 2 → α)
    (X : α) (P : RelationParams 1 → α) (w : α → ClassicalDegree)
    (E : ℕ ≃ DecodedDomain (w ∘ d)) (f : ℕ → ℕ)
    (hf : ∀ n u, decodedBinary (w ∘ F) (E n).1 (E u).1 ↔ f n = u)
    (i : ℕ) (hX : w X = (E i).1) :
    (modelTracePredicateFormula d R F X P).Realize w ↔
      computationTrace (w ∘ P) E =
        modelTrace (fun n u => decodedBinary (w ∘ R) (E n).1 (E u).1) f i := by
  rw [realize_modelTracePredicate_raw]
  constructor
  · intro h
    ext n
    change decodedUnary (w ∘ P) (E n).1 ↔ _
    rw [h _ (E n).2]
    constructor
    · rintro ⟨u,hu,hF,hR⟩
      let k := E.symm ⟨u,hu⟩
      have hk : (E k).1 = u := congrArg Subtype.val (E.apply_symm_apply _)
      have hfk : f n = k := (hf n k).mp (hk.symm ▸ hF)
      change decodedBinary (w ∘ R) (E (f n)).1 (E i).1
      simpa only [hfk,hk,hX] using hR
    · intro hR
      exact ⟨(E (f n)).1,(E (f n)).2,(hf n (f n)).mpr rfl,
        by simpa only [modelTrace,Set.mem_ofPred_eq,hX] using hR⟩
  · intro h n hn
    let k := E.symm ⟨n,hn⟩
    have hk : (E k).1 = n := congrArg Subtype.val (E.apply_symm_apply _)
    have hP : decodedUnary (w ∘ P) n ↔
        decodedBinary (w ∘ R) (E (f k)).1 (E i).1 := by
      have he := Set.ext_iff.mp h k
      change decodedUnary (w ∘ P) (E k).1 ↔ _ at he
      simpa only [modelTrace,Set.mem_ofPred_eq,hk] using he
    rw [hP]
    constructor
    · intro hR
      exact ⟨(E (f k)).1,(E (f k)).2,
        by simpa only [hk] using (hf k (f k)).mpr rfl,
        by simpa only [modelTrace,Set.mem_ofPred_eq,hX] using hR⟩
    · rintro ⟨u,hu,hF,hR⟩
      let l := E.symm ⟨u,hu⟩
      have hl : (E l).1 = u := congrArg Subtype.val (E.apply_symm_apply _)
      have hfl : f k = l := (hf k l).mp (by simpa only [hk,hl] using hF)
      simpa only [hfl,hl,hX] using hR

/-- Compare native traces of two independently represented models, using one
external standard arithmetic domain and two existentially bound predicate codes. -/
noncomputable def modelTraceEquivalentFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R0 F0 : RelationParams 2 → α) (X0 : α)
    (R1 F1 : RelationParams 2 → α) (X1 : α) : Language.order.Formula α :=
  let P0 : RelationParams 1 → α ⊕ (RelationParams 1 ⊕ RelationParams 1) :=
    Sum.inr ∘ Sum.inl
  let P1 : RelationParams 1 → α ⊕ (RelationParams 1 ⊕ RelationParams 1) :=
    Sum.inr ∘ Sum.inr
  ((modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R0)
      (Sum.inl ∘ F0) (Sum.inl X0) P0 ⊓
    modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R1)
      (Sum.inl ∘ F1) (Sum.inl X1) P1) ⊓
   (reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
      (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) P0 P1 ⊓
    reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
      (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z) P1 P0)).iExs
      (RelationParams 1 ⊕ RelationParams 1)

/-- Both directions, with actual witnesses constructed for the same original traces. The two model
relations and omega graphs may differ completely. -/
theorem realize_modelTraceEquivalentFormula {α : Type}
    (d : RelationParams 1 → α) (s : RelationParams 2 → α)
    (a m : RelationParams 3 → α) (z : α)
    (R0 F0 : RelationParams 2 → α) (X0 : α)
    (R1 F1 : RelationParams 2 → α) (X1 : α)
    (w : α → ClassicalDegree) (E : ℕ ≃ DecodedDomain (w ∘ d))
    (hz : (E 0).1 = w z)
    (hs : ∀ i j, decodedBinary (w ∘ s) (E i).1 (E j).1 ↔ j = i+1)
    (ha : ∀ i j k, decodedTernary (w ∘ a) (E i).1 (E j).1 (E k).1 ↔ k = i+j)
    (hm : ∀ i j k, decodedTernary (w ∘ m) (E i).1 (E j).1 (E k).1 ↔ k = i*j)
    (f0 f1 : ℕ → ℕ)
    (hf0 : ∀ n u, decodedBinary (w ∘ F0) (E n).1 (E u).1 ↔ f0 n = u)
    (hf1 : ∀ n u, decodedBinary (w ∘ F1) (E n).1 (E u).1 ↔ f1 n = u)
    (i j : ℕ) (hX0 : w X0 = (E i).1) (hX1 : w X1 = (E j).1) :
    (modelTraceEquivalentFormula d s a m z R0 F0 X0 R1 F1 X1).Realize w ↔
      SetEquivalent
        (modelTrace (fun n u => decodedBinary (w ∘ R0) (E n).1 (E u).1) f0 i)
        (modelTrace (fun n u => decodedBinary (w ∘ R1) (E n).1 (E u).1) f1 j) := by
  let T0 := modelTrace (fun n u => decodedBinary (w ∘ R0) (E n).1 (E u).1) f0 i
  let T1 := modelTrace (fun n u => decodedBinary (w ∘ R1) (E n).1 (E u).1) f1 j
  have hbody (q : (RelationParams 1 ⊕ RelationParams 1) → ClassicalDegree) :
      ((modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R0)
          (Sum.inl ∘ F0) (Sum.inl X0) (Sum.inr ∘ Sum.inl) ⊓
        modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R1)
          (Sum.inl ∘ F1) (Sum.inl X1) (Sum.inr ∘ Sum.inr)) ⊓
       (reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
          (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
          (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) ⊓
        reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
          (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
          (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl))).Realize (Sum.elim w q) ↔
      (computationTrace (q ∘ Sum.inl) E = T0 ∧
       computationTrace (q ∘ Sum.inr) E = T1) ∧
       SetEquivalent (computationTrace (q ∘ Sum.inl) E)
         (computationTrace (q ∘ Sum.inr) E) := by
    simp only [Formula.realize_inf]
    rw [realize_modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R0)
      (Sum.inl ∘ F0) (Sum.inl X0) (Sum.inr ∘ Sum.inl) (Sum.elim w q) E f0 hf0 i hX0]
    rw [realize_modelTracePredicateFormula (Sum.inl ∘ d) (Sum.inl ∘ R1)
      (Sum.inl ∘ F1) (Sum.inl X1) (Sum.inr ∘ Sum.inr) (Sum.elim w q) E f1 hf1 j hX1]
    rw [realize_reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
      (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
      (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (Sum.elim w q) E hz hs ha hm]
    rw [realize_reductionTraceFormula (Sum.inl ∘ d) (Sum.inl ∘ s)
      (Sum.inl ∘ a) (Sum.inl ∘ m) (Sum.inl z)
      (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) (Sum.elim w q) E hz hs ha hm]
    rfl
  simp only [modelTraceEquivalentFormula,Formula.realize_iExs,hbody]
  constructor
  · rintro ⟨q,⟨h0,h1⟩,he⟩
    rwa [h0,h1] at he
  · intro he
    obtain ⟨p0,h0⟩ := exists_computationTrace_code (w ∘ d) E T0
    obtain ⟨p1,h1⟩ := exists_computationTrace_code (w ∘ d) E T1
    refine ⟨Sum.elim p0 p1,⟨h0,h1⟩,?_⟩
    change SetEquivalent (computationTrace p0 E) (computationTrace p1 E)
    rwa [h0,h1]

end TuringJump.OrderLanguage
