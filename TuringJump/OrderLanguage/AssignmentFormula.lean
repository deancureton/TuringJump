module

public import TuringJump.OrderLanguage.ModelDegreeDoubleJump
public import TuringJump.Models.Abstract.RealFormula

/-! # Finite pure-order syntax for local assignments

The graph is total on internal real names, onto its coded ideal, and preserves
and reflects the internal degree order. Global extendability is separate.
-/

@[expose] public section
namespace TuringJump.OrderLanguage
open FirstOrder FirstOrder.Language Coding Models

/-- Reuse the original domain and membership names instead of adding a second
presentation for each fixed internal formula. -/
noncomputable def interpretedFiniteFormula {α : Type} {k : ℕ}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α)
    (φ : membershipLanguage.Formula (Fin k)) (x : Fin k → α) : Language.order.Formula α :=
  (codedMembershipFormula φ).relabel (Sum.elim x (Sum.elim d R))

noncomputable def interpretedRealFormula {α : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α) (x : α) : Language.order.Formula α :=
  decodedUnaryFormula d x ⊓ interpretedFiniteFormula d R (intrinsicRealFormula (0 : Fin 1)) ![x]

/-- Domain guards ensure that free objects denote original model elements. -/
noncomputable def interpretedReductionFormula {α : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α) (x y : α) : Language.order.Formula α :=
  (decodedUnaryFormula d x ⊓ decodedUnaryFormula d y) ⊓
    interpretedFiniteFormula d R (intrinsicReductionFormula (0 : Fin 2) 1) ![x,y]

theorem interpretedFiniteFormula_context {α β : Type} {k : ℕ}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α)
    (φ : membershipLanguage.Formula (Fin k)) (x : Fin k → α)
    (r : α → β) (v : β → ClassicalDegree) :
    (interpretedFiniteFormula d R φ x).Realize (v ∘ r) ↔
      (interpretedFiniteFormula (r ∘ d) (r ∘ R) φ (r ∘ x)).Realize v := by
  simp only [interpretedFiniteFormula,Formula.realize_relabel]
  have he : (v ∘ r) ∘ Sum.elim x (Sum.elim d R) =
      v ∘ Sum.elim (r ∘ x) (Sum.elim (r ∘ d) (r ∘ R)) := by
    funext u; rcases u with u | (u | u) <;> rfl
  rw [he]

theorem interpretedRealFormula_context {α β : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α) (x : α)
    (r : α → β) (v : β → ClassicalDegree) :
    (interpretedRealFormula d R x).Realize (v ∘ r) ↔
      (interpretedRealFormula (r ∘ d) (r ∘ R) (r x)).Realize v := by
  simp only [interpretedRealFormula,Formula.realize_inf,realize_unaryCodeFormula]
  have hx : r ∘ ![x] = ![r x] := by funext i; fin_cases i; rfl
  rw [← hx,← interpretedFiniteFormula_context]
  rfl

theorem interpretedReductionFormula_context {α β : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α) (x y : α)
    (r : α → β) (v : β → ClassicalDegree) :
    (interpretedReductionFormula d R x y).Realize (v ∘ r) ↔
      (interpretedReductionFormula (r ∘ d) (r ∘ R) (r x) (r y)).Realize v := by
  simp only [interpretedReductionFormula,Formula.realize_inf,realize_unaryCodeFormula]
  have hx : r ∘ ![x,y] = ![r x,r y] := by funext i; fin_cases i <;> rfl
  rw [← hx,← interpretedFiniteFormula_context]
  rfl

/-- A purely logical local assignment condition. Actual native graph codes and
quotient maps, rather than this specification alone, discharge existence. -/
def AssignmentCondition {M : Type*} [LE M]
    (real : M → Prop) (red : M → M → Prop)
    (ideal : M → Prop) (graph : M → M → Prop) : Prop :=
  (∀ x y, graph x y → real x ∧ ideal y) ∧
  (∀ x, real x → ∃ y, graph x y) ∧
  (∀ y, ideal y → ∃ x, graph x y) ∧
  ∀ x x' y y', graph x y → graph x' y' → (y ≤ y' ↔ red x x')

/-- A finite formula using only the order relation and equality, parametrized
by finite codes and fixed translated internal real/order predicates. -/
noncomputable def localAssignmentFormula {α : Type}
    (real : Language.order.Formula (α ⊕ Unit))
    (red : Language.order.Formula (α ⊕ Fin 2))
    (I : RelationParams 1 → α) (G : RelationParams 2 → α) : Language.order.Formula α :=
  (((decodedBinaryFormula (Sum.inl ∘ G) (Sum.inr (0 : Fin 2)) (Sum.inr 1)).imp
    (real.relabel (Sum.elim Sum.inl (fun _ => Sum.inr (0 : Fin 2))) ⊓
      decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr 1))).iAlls (Fin 2)) ⊓
  (((real.imp
    ((decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ G) (Sum.inl (Sum.inr ()))
      (Sum.inr ())).iExs Unit)).iAlls Unit) ⊓
  (((decodedUnaryFormula (Sum.inl ∘ I) (Sum.inr ())).imp
    ((decodedBinaryFormula (Sum.inl ∘ Sum.inl ∘ G) (Sum.inr ())
      (Sum.inl (Sum.inr ()))).iExs Unit)).iAlls Unit) ⊓
  (((decodedBinaryFormula (Sum.inl ∘ G) (Sum.inr (0 : Fin 4)) (Sum.inr 2) ⊓
      decodedBinaryFormula (Sum.inl ∘ G) (Sum.inr 1) (Sum.inr 3)).imp
    (((Term.var (Sum.inl (Sum.inr 2))).le (Term.var (Sum.inl (Sum.inr 3)))).iff
      (red.relabel (Sum.elim Sum.inl (fun i => Sum.inr (if i = 0 then 0 else 1)))))).iAlls (Fin 4)))

private theorem leAtom_model {α : Type} (x y : α) (w : α → ClassicalDegree) :
    (show Language.order.Formula α from
      (Term.var (Sum.inl x)).le (Term.var (Sum.inl y))).Realize w ↔ w x ≤ w y := Iff.rfl

theorem realize_localAssignmentFormula {α : Type}
    (real : Language.order.Formula (α ⊕ Unit))
    (red : Language.order.Formula (α ⊕ Fin 2))
    (I : RelationParams 1 → α) (G : RelationParams 2 → α)
    (w : α → ClassicalDegree) :
    (localAssignmentFormula real red I G).Realize w ↔
      AssignmentCondition
        (fun x => real.Realize (Sum.elim w (fun _ => x)))
        (fun x x' => red.Realize (Sum.elim w ![x,x']))
        (decodedUnary (w ∘ I)) (decodedBinary (w ∘ G)) := by
  have hreal (b : Fin 2 → ClassicalDegree) :
      (fun x => Sum.elim w b (Sum.elim Sum.inl (fun _ : Unit => Sum.inr (0 : Fin 2)) x)) =
        Sum.elim w (fun _ : Unit => b 0) := by
    funext x; rcases x with x | x
    · rfl
    · cases x; rfl
  have hred (b : Fin 4 → ClassicalDegree) :
      (fun x => Sum.elim w b (Sum.elim Sum.inl
        (fun i : Fin 2 => Sum.inr (if i = 0 then 0 else 1)) x)) = Sum.elim w ![b 0,b 1] := by
    funext x; rcases x with x | x
    · rfl
    · fin_cases x <;> rfl
  simp only [localAssignmentFormula,Formula.realize_inf,Formula.realize_iAlls,
    Formula.realize_iExs,Formula.realize_imp,Formula.realize_iff,Formula.realize_relabel,
    realize_binaryCodeFormula,realize_unaryCodeFormula,leAtom_model]
  simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr,and_assoc]
  simp only [hreal,hred]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hxy
      exact h0 ![x,y] hxy
    · intro x hx
      obtain ⟨y,hy⟩ := h1 (fun _ => x) hx
      exact ⟨y (),hy⟩
    · intro y hy
      obtain ⟨x,hx⟩ := h2 (fun _ => y) hy
      exact ⟨x (),hx⟩
    · intro x x' y y' hxy hx'y'
      exact h3 ![x,x',y,y'] ⟨hxy,hx'y'⟩
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro b hb
      exact h0 (b 0) (b 1) hb
    · intro x hx
      obtain ⟨y,hy⟩ := h1 (x ()) hx
      exact ⟨fun _ => y,hy⟩
    · intro y hy
      obtain ⟨x,hx⟩ := h2 (y ()) hy
      exact ⟨fun _ => x,hx⟩
    · intro b hb
      exact h3 (b 0) (b 1) (b 2) (b 3) hb.1 hb.2

/-- Finite local assignment syntax with internally recognized real names and
native reduction; all remaining parameters are finite degree codes. -/
noncomputable def assignmentFormula {α : Type}
    (d : RelationParams 1 → α) (R : RelationParams 2 → α)
    (I : RelationParams 1 → α) (G : RelationParams 2 → α) : Language.order.Formula α :=
  localAssignmentFormula
    (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ()))
    (interpretedReductionFormula (Sum.inl ∘ d) (Sum.inl ∘ R)
      (Sum.inr (0 : Fin 2)) (Sum.inr 1)) I G

theorem realize_assignmentFormula
    (d : RelationCode 1) (R : RelationCode 2) (I : RelationCode 1) (G : RelationCode 2) :
    (assignmentFormula d R I G).Realize id ↔
      AssignmentCondition
        (fun x => (interpretedRealFormula d R x).Realize id)
        (fun x y => (interpretedReductionFormula d R x y).Realize id)
        (decodedUnary I) (decodedBinary G) := by
  rw [assignmentFormula,realize_localAssignmentFormula]
  have hreal (x : ClassicalDegree) :
      (interpretedRealFormula (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())).Realize
        (Sum.elim id (fun _ : Unit => x)) ↔ (interpretedRealFormula d R x).Realize id := by
    simpa only [Function.comp_def,Function.id_def,Sum.elim_inl,Sum.elim_inr] using
      interpretedRealFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R) (Sum.inr ())
        (Sum.elim id (fun _ : Unit => x)) id
  have hred (x y : ClassicalDegree) :
      (interpretedReductionFormula (Sum.inl ∘ d) (Sum.inl ∘ R)
        (Sum.inr (0 : Fin 2)) (Sum.inr 1)).Realize (Sum.elim id ![x,y]) ↔
      (interpretedReductionFormula d R x y).Realize id := by
    simpa only [Function.comp_def,Function.id_def,Sum.elim_inl,Sum.elim_inr,
      Matrix.cons_val_zero,Matrix.cons_val_one] using
      interpretedReductionFormula_context (Sum.inl ∘ d) (Sum.inl ∘ R)
        (Sum.inr (0 : Fin 2)) (Sum.inr 1) (Sum.elim id ![x,y]) id
  simp only [AssignmentCondition,hreal,hred,Function.id_comp]

-- The structure parameter ranges over arbitrary interpretations on ℕ.
set_option linter.concreteInstances false in
/-- Translation reuses the prescribed coding domain and membership code. -/
theorem realize_interpretedFiniteFormula [membershipLanguage.Structure ℕ]
    (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
    {k : ℕ} (φ : membershipLanguage.Formula (Fin k)) (v : Fin k → ℕ) :
    (interpretedFiniteFormula d r φ (fun i => (E (v i)).val)).Realize id ↔ φ.Realize v := by
  let e : ℕ ↪ ClassicalDegree :=
    ⟨fun n => (E n).val,fun _ _ he => E.injective (Subtype.ext he)⟩
  have hd : ∀ x, decodedUnary d x ↔ ∃ n, e n = x := by
    intro x
    constructor
    · intro hx
      exact ⟨E.symm ⟨x,hx⟩,congrArg Subtype.val (E.apply_symm_apply ⟨x,hx⟩)⟩
    · rintro ⟨n,rfl⟩; exact (E n).property
  have hm : ∀ u : Fin 2 → ℕ, decodedBinary r (e (u 0)) (e (u 1)) ↔
      Structure.RelMap (L := membershipLanguage) orderRel.le u :=
    fun u => (hr _ _).trans (hR u).symm
  rw [interpretedFiniteFormula,Formula.realize_relabel]
  exact realize_codedMembershipFormula e d r hd hm φ v

section
-- These results quantify over arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ a : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le a ↔ R (a 0) (a 1))
    (d : RelationCode 1) (r : RelationCode 2) (E : ℕ ≃ DecodedDomain d)
    (hr : ∀ i j, decodedBinary r (E i).val (E j).val ↔ R i j)
    {ω z : ℕ} {f : ℕ → ℕ} (h : Coding.MembershipSyntax.StandardOmegaWitness R ω z f)
    (hExt : ∀ a b, (∀ u, R u a ↔ R u b) → a = b)
include hR hr h hExt

theorem realize_interpretedRealFormula_numeral (i : ℕ) :
    (interpretedRealFormula d r (E i).val).Realize id ↔ modelReal R ω i := by
  rw [interpretedRealFormula,Formula.realize_inf,realize_unaryCodeFormula]
  have hc := realize_interpretedFiniteFormula R hR d r E hr (intrinsicRealFormula (0 : Fin 1)) ![i]
  have hv : (fun j : Fin 1 => (E (![i] j)).val) = ![(E i).val] := by funext j; fin_cases j; rfl
  rw [hv] at hc
  rw [hc,intrinsicRealFormula_model R hR _ _ h hExt]
  exact and_iff_right (E i).property

theorem realize_interpretedRealFormula (x : ClassicalDegree) :
    (interpretedRealFormula d r x).Realize id ↔
      ∃ i, x = (E i).val ∧ modelReal R ω i := by
  constructor
  · intro hx
    have hd := (Formula.realize_inf.mp hx).1
    have hxD : decodedUnary d x := (realize_unaryCodeFormula d x id).mp hd
    let i := E.symm ⟨x,hxD⟩
    have he : (E i).val = x := congrArg Subtype.val (E.apply_symm_apply ⟨x,hxD⟩)
    refine ⟨i,he.symm,?_⟩
    exact (realize_interpretedRealFormula_numeral R hR d r E hr h hExt i).mp (he ▸ hx)
  · rintro ⟨i,rfl,hi⟩
    exact (realize_interpretedRealFormula_numeral R hR d r E hr h hExt i).mpr hi

include hR hr h hExt in
/-- The original guarded object names have their actual native degree order. -/
theorem realize_interpretedReductionFormula_numeral
    (hmodel : ℕ ⊨ membershipTheory) {A M : ℕ}
    (hLiteral : (arithmeticGraphAxiomsFormula (0 : Fin 4) 1 2 3).Realize ![ω,z,A,M])
    (i j : ℕ) :
    (interpretedReductionFormula d r (E i).val (E j).val).Realize id ↔
      SetReducible (modelTrace R f i) (modelTrace R f j) := by
  rw [interpretedReductionFormula,Formula.realize_inf,Formula.realize_inf,
    realize_unaryCodeFormula,realize_unaryCodeFormula]
  have hc := realize_interpretedFiniteFormula R hR d r E hr
    (intrinsicReductionFormula (0 : Fin 2) 1) ![i,j]
  have hv : (fun k : Fin 2 => (E (![i,j] k)).val) = ![(E i).val,(E j).val] := by
    funext k; fin_cases k <;> rfl
  rw [hv] at hc
  rw [hc,intrinsicReductionFormula_model R hR hmodel h hExt hLiteral]
  exact and_iff_right ⟨(E i).property,(E j).property⟩

end
end TuringJump.OrderLanguage
