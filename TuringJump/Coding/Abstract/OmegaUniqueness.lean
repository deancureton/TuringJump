module

public import TuringJump.Coding.Abstract.OmegaArithmetic

/-! # Unique omega and zero in arbitrary represented membership models -/

@[expose] public section
namespace TuringJump.Coding.MembershipSyntax
open FirstOrder FirstOrder.Language Models

def InductiveR (R : ℕ → ℕ → Prop) (a : ℕ) : Prop :=
  (∃ z, R z a ∧ ∀ u, ¬ R u z) ∧
    ∀ x, R x a → ∃ y, R y a ∧ ∀ u, R u y ↔ u = x ∨ R u x

section
variable [membershipLanguage.Structure ℕ] (R : ℕ → ℕ → Prop)
    (hR : ∀ b : Fin 2 → ℕ, Structure.RelMap (L := membershipLanguage) orderRel.le b ↔ R (b 0) (b 1))
include hR

-- These results retain arbitrary membership interpretations on ℕ.
set_option linter.concreteInstances false in
private theorem mem_sem {n : ℕ} (x y : Fin n) (v : Fin n → ℕ) (e : Empty → ℕ) :
    (memB x y).Realize e v ↔ R (v x) (v y) := hR _

set_option linter.concreteInstances false in
private theorem empty_sem {n : ℕ} (x : Fin n) (v : Fin n → ℕ) (e : Empty → ℕ) :
    (emptyB x).Realize e v ↔ ∀ u, ¬ R u (v x) := by
  simp only [emptyB,BoundedFormula.realize_all,BoundedFormula.realize_not,
    mem_sem R hR,Fin.snoc_last,Fin.snoc_castSucc]

set_option linter.concreteInstances false in
private theorem succ_sem {n : ℕ} (x y : Fin n) (v : Fin n → ℕ) (e : Empty → ℕ) :
    (successorB x y).Realize e v ↔ ∀ u, R u (v y) ↔ u = v x ∨ R u (v x) := by
  simp only [successorB,BoundedFormula.realize_all,BoundedFormula.realize_iff,
    BoundedFormula.realize_sup,mem_sem R hR,eqB,BoundedFormula.Realize,
    Term.realize_var,Sum.elim_inr,Fin.snoc_last,Fin.snoc_castSucc]

set_option linter.concreteInstances false in
private theorem inductive_sem {n : ℕ} (x : Fin n) (v : Fin n → ℕ) (e : Empty → ℕ) :
    (inductiveB x).Realize e v ↔ InductiveR R (v x) := by
  simp only [inductiveB,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,mem_sem R hR,
    empty_sem R hR,succ_sem R hR,Fin.snoc_last,Fin.snoc_castSucc,InductiveR]

set_option linter.concreteInstances false in
private theorem subset_sem {n : ℕ} (x y : Fin n) (v : Fin n → ℕ) (e : Empty → ℕ) :
    (omegaSubsetB x y).Realize e v ↔ ∀ u, R u (v x) → R u (v y) := by
  simp only [omegaSubsetB,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    mem_sem R hR,Fin.snoc_last,Fin.snoc_castSucc]

set_option linter.concreteInstances false in
theorem standardOmegaFormula_model (ω : ℕ) :
    standardOmegaFormula.Realize ![ω] ↔
      InductiveR R ω ∧ ∀ a, InductiveR R a → ∀ u, R u ω → R u a := by
  rw [standardOmegaFormula,Formula.realize_relabel,BoundedFormula.realize_toFormula]
  simp only [standardOmegaB,BoundedFormula.realize_inf,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,inductive_sem R hR,subset_sem R hR]
  rfl

set_option linter.concreteInstances false in
theorem standardOmegaFormula_unique
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) {ω η : ℕ}
    (hω : standardOmegaFormula.Realize ![ω]) (hη : standardOmegaFormula.Realize ![η]) : ω = η := by
  obtain ⟨hω,hωleast⟩ := (standardOmegaFormula_model R hR ω).mp hω
  obtain ⟨hη,hηleast⟩ := (standardOmegaFormula_model R hR η).mp hη
  exact hExt ω η (fun u => ⟨hωleast η hη u,hηleast ω hω u⟩)

set_option linter.concreteInstances false in
theorem emptyFormula_unique
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) {x y : ℕ}
    (hx : (emptyObjectFormula (0 : Fin 1)).Realize ![x])
    (hy : (emptyObjectFormula (0 : Fin 1)).Realize ![y]) : x = y := by
  have hx := (emptyFormula_semantics R hR x).mp hx
  have hy := (emptyFormula_semantics R hR y).mp hy
  exact hExt x y (fun u => iff_of_false (hx u) (hy u))

set_option linter.concreteInstances false in
/-- The arithmetic compiler may bind its own omega/zero names; literal recognition forces them to
be the same model objects as the original witness. -/
theorem StandardOmegaWitness.rebase {ω z : ℕ} {f : ℕ → ℕ}
    (h : StandardOmegaWitness R ω z f)
    (hExt : ∀ x y, (∀ u, R u x ↔ R u y) → x = y) {η e : ℕ}
    (hη : standardOmegaFormula.Realize ![η])
    (he : (emptyObjectFormula (0 : Fin 1)).Realize ![e]) : StandardOmegaWitness R η e f := by
  have hω := standardOmegaFormula_unique R hR hExt hη h.1
  have hz := emptyFormula_unique R hR hExt he h.2.1
  subst η
  subst e
  exact h

set_option linter.concreteInstances false in
/-- Extract the two literal named-set conditions without any actual-universe
assumption or choice of the remaining graph parameters. -/
theorem arithmeticGraphAxioms_names {α : Type} (ω z a m : α) (v : α → ℕ)
    (h : (arithmeticGraphAxiomsFormula ω z a m).Realize v) :
    standardOmegaFormula.Realize ![v ω] ∧
      (emptyObjectFormula (0 : Fin 1)).Realize ![v z] := by
  have hh := h
  simp only [arithmeticGraphAxiomsFormula,Formula.realize_inf] at hh
  constructor
  · have hv : v ∘ (fun _ : Fin 1 => ω) = ![v ω] := by funext i; fin_cases i; rfl
    apply (standardOmegaFormula_model R hR (v ω)).mpr
    have hω : standardOmegaFormula.Realize ![v ω] := by
      simpa only [Formula.realize_relabel,hv] using hh.1
    exact (standardOmegaFormula_model R hR (v ω)).mp hω
  · have he := hh.2.1
    rw [emptyObjectFormula,Formula.realize_relabel] at he ⊢
    have hv : v ∘ Sum.elim Empty.elim (fun _ : Fin 1 => z) =
        ![v z] ∘ Sum.elim Empty.elim (fun _ : Fin 1 => (0 : Fin 1)) := by
      funext i
      cases i with
      | inl i => exact Empty.elim i
      | inr i => fin_cases i; rfl
    rwa [hv] at he

end
end TuringJump.Coding.MembershipSyntax
